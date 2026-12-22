package io.kasp.check.fir

import io.kasp.check.AspText
import io.kasp.check.Kind
import io.kasp.check.Navigation
import io.kasp.check.NavigationObserver
import io.kasp.KaspError
import io.kasp.check.Schemas
import io.kasp.check.StatementChecks
import java.util.Collections
import java.util.IdentityHashMap
import org.jetbrains.kotlin.fir.symbols.SymbolInternals
import org.jetbrains.kotlin.KtOffsetsOnlySourceElement
import org.jetbrains.kotlin.diagnostics.DiagnosticReporter
import org.jetbrains.kotlin.diagnostics.reportOn
import org.jetbrains.kotlin.fir.FirElement
import org.jetbrains.kotlin.fir.FirSession
import org.jetbrains.kotlin.fir.analysis.checkers.MppCheckerKind
import org.jetbrains.kotlin.fir.analysis.checkers.context.CheckerContext
import org.jetbrains.kotlin.fir.analysis.checkers.expression.FirFunctionCallChecker
import org.jetbrains.kotlin.fir.expressions.FirFunctionCall
import org.jetbrains.kotlin.fir.expressions.arguments
import org.jetbrains.kotlin.fir.references.FirResolvedErrorReference
import org.jetbrains.kotlin.fir.references.toResolvedCallableSymbol
import org.jetbrains.kotlin.fir.resolve.providers.firProvider
import org.jetbrains.kotlin.fir.visitors.FirVisitorVoid
import org.jetbrains.kotlin.name.FqName

/**
 * Checks the text of every `rules(text)`, `module += text` and `+text` of an [io.kasp.AspModule] in the
 * files of one compilation ([session]): see [StatementChecks] for what is checked. Texts of a module whose scope
 * the plug-in follows ([ModuleScopes]) are also checked against the schemas the module certainly has, and its
 * `input` and `output` calls against each other.
 */
internal class ModuleTextChecker(private val session: FirSession, private val diagnostics: KaspDiagnostics) :
    FirFunctionCallChecker(MppCheckerKind.Common) {
    /**
     * The module texts of the compilation that end inside a statement. Any other text may continue such a text
     * (a module can be passed to functions in other files), and then where its statements start and end is
     * unknown; but not a text of a closed module scope with no such text, since every text of that module is in
     * the scope.
     */
    private val openTexts: Set<FirFunctionCall>? by lazy { scanForOpenTexts() }

    private val scopes = ModuleScopes(session)

    context(context: CheckerContext, reporter: DiagnosticReporter)
    override fun check(expression: FirFunctionCall) {
        try {
            val text = moduleText(expression, session)
            if (text == null) {
                checkDeclaration(expression)
                return
            }
            val analysis = analysis(expression)
            val at = analysis?.texts?.get(expression)
            val open = openTexts
            val boundsKnown = open != null &&
                (open.isEmpty() || analysis != null && at != null && analysis.scope.closed && analysis.texts.keys.none { it in open })
            val schemas = if (analysis != null && at != null) analysis.scope.schemasAt(at) else Schemas.None
            for (finding in StatementChecks.check(text, boundsKnown, schemas, NAVIGATION_DUMP?.let(::dumpNavigation))) {
                reporter.reportOn(KtOffsetsOnlySourceElement(finding.start, finding.end), diagnostics.factories.getValue(finding.kind), finding.message)
            }
        } catch (e: LinkageError) {
            failed(expression, e)
        } catch (e: RuntimeException) {
            failed(expression, e)
        } catch (e: StackOverflowError) {
            failed(expression, e) // kasp's parser on a deeply nested term
        }
    }

    /**
     * An `input` or `output` whose type kasp cannot map, or that registers a schema conflicting with one registered
     * before it.
     */
    context(context: CheckerContext, reporter: DiagnosticReporter)
    private fun checkDeclaration(expression: FirFunctionCall) {
        val id = expression.calleeReference.toResolvedCallableSymbol()?.callableId ?: return
        if (id.classId?.asString() != "io/kasp/AspModule" || id.callableName.asString() !in DECLARATIONS) return
        val analysis = analysis(expression) ?: return
        val declaration = analysis.declarations[expression] ?: return
        declaration.failure?.let { message ->
            expression.source?.let { reporter.reportOn(it, diagnostics.factories.getValue(Kind.MAPPING), "ASP: $message") }
        }
        for (conflict in analysis.scope.conflicts().filter { it.declaration === declaration }) {
            val error = KaspError.ArityMismatch(conflict.predicate, conflict.expected, conflict.actual, "conflicting mappings")
            val source = expression.source ?: continue
            reporter.reportOn(source, diagnostics.factories.getValue(Kind.ARITY), "ASP: ${error.message}")
        }
    }

    context(context: CheckerContext)
    @OptIn(SymbolInternals::class)
    private fun analysis(call: FirFunctionCall): ModuleScopes.Analysis? = scopes.analysisOf(call, context.containingFileSymbol?.fir ?: return null)

    context(context: CheckerContext, reporter: DiagnosticReporter)
    private fun failed(expression: FirFunctionCall, e: Throwable) {
        val source = expression.source ?: return
        reporter.reportOn(source, diagnostics.factories.getValue(Kind.FAILED), "kasp-check could not check this text: $e")
    }

    /** Reads every module text of the compilation; a text that cannot be read counts as open. Null if the files cannot be listed. */
    private fun scanForOpenTexts(): Set<FirFunctionCall>? {
        val open: MutableSet<FirFunctionCall> = Collections.newSetFromMap(IdentityHashMap())
        val provider = session.firProvider
        val packages = provider.symbolProvider.symbolNamesProvider.getPackageNames() ?: return null
        val visitor = object : FirVisitorVoid() {
            override fun visitElement(element: FirElement) {
                element.acceptChildren(this)
            }

            override fun visitFunctionCall(functionCall: FirFunctionCall) {
                val ends = try {
                    moduleText(functionCall, session)?.let { StatementChecks.endsInsideStatement(it) } ?: false
                } catch (_: LinkageError) {
                    true
                } catch (_: RuntimeException) {
                    true
                } catch (_: StackOverflowError) {
                    true
                }
                if (ends) open += functionCall
                visitElement(functionCall)
            }
        }
        for (name in packages) {
            for (file in provider.getFirFilesByPackage(FqName(name))) file.accept(visitor)
        }
        return open
    }

    private companion object {
        /** A test hook: where to write what the plug-in made of each navigation atom it checked. */
        val NAVIGATION_DUMP: String? get() = System.getProperty("kasp.check.dumpNavigation")

        fun dumpNavigation(file: String): NavigationObserver = { statement, result ->
            val verdict = when (result) {
                Navigation.Result.Fine -> "fine"
                Navigation.Result.Unknown -> "unknown"
                is Navigation.Result.Error -> "error\t${result.error.message}"
            }
            val line = "${statement.replace(Regex("\\s+"), " ")}\t$verdict".replace('\n', ' ')
            synchronized(ModuleTextChecker) { java.io.File(file).appendText("$line\n") }
        }

        val TEXT_CALLS = setOf("rules", "plusAssign", "unaryPlus")
        val DECLARATIONS = setOf("input", "output")

        /**
         * The text that [call] adds to a module, if it is one of the module's text calls and resolved without
         * error (`rules(5)` is a type error, not a text).
         */
        fun moduleText(call: FirFunctionCall, session: FirSession): AspText? {
            if (call.calleeReference is FirResolvedErrorReference) return null
            val id = call.calleeReference.toResolvedCallableSymbol()?.callableId ?: return null
            val name = id.callableName.asString()
            if (id.classId?.asString() != "io/kasp/AspModule" || name !in TEXT_CALLS) return null
            val argument = (if (name == "unaryPlus") call.extensionReceiver else call.arguments.singleOrNull()) ?: return null
            val extraction = TextExtraction(session)
            return with(extraction) { if (argument.isString()) extraction.text(argument) else null }
        }
    }
}
