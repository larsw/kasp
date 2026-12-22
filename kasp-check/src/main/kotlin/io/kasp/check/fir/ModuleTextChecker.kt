package io.kasp.check.fir

import io.kasp.check.AspText
import io.kasp.check.Kind
import io.kasp.check.StatementChecks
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
 * files of one compilation ([session]): see [StatementChecks] for what is checked.
 */
internal class ModuleTextChecker(private val session: FirSession, private val diagnostics: KaspDiagnostics) :
    FirFunctionCallChecker(MppCheckerKind.Common) {
    /**
     * Whether a module text anywhere in the compilation ends inside a statement. Then any other text may
     * continue that statement (a module can be passed to functions in other files), and where its
     * statements start and end is unknown.
     */
    private val anyOpenText: Boolean by lazy { scanForOpenText() }

    context(context: CheckerContext, reporter: DiagnosticReporter)
    override fun check(expression: FirFunctionCall) {
        try {
            val text = moduleText(expression, session) ?: return
            for (finding in StatementChecks.check(text, boundsKnown = !anyOpenText)) {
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

    context(context: CheckerContext, reporter: DiagnosticReporter)
    private fun failed(expression: FirFunctionCall, e: Throwable) {
        val source = expression.source ?: return
        reporter.reportOn(source, diagnostics.factories.getValue(Kind.FAILED), "kasp-check could not check this text: $e")
    }

    /** Reads every module text of the compilation; a text that cannot be read counts as open. */
    private fun scanForOpenText(): Boolean {
        val provider = session.firProvider
        val packages = provider.symbolProvider.symbolNamesProvider.getPackageNames() ?: return true
        var open = false
        val visitor = object : FirVisitorVoid() {
            override fun visitElement(element: FirElement) {
                if (!open) element.acceptChildren(this)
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
                if (ends) open = true
                visitElement(functionCall)
            }
        }
        for (name in packages) {
            for (file in provider.getFirFilesByPackage(FqName(name))) {
                if (open) return true
                file.accept(visitor)
            }
        }
        return open
    }

    private companion object {
        val TEXT_CALLS = setOf("rules", "plusAssign", "unaryPlus")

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
