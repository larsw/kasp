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
import org.jetbrains.kotlin.fir.declarations.FirFile
import org.jetbrains.kotlin.fir.expressions.FirFunctionCall
import org.jetbrains.kotlin.fir.expressions.arguments
import org.jetbrains.kotlin.fir.references.toResolvedCallableSymbol
import org.jetbrains.kotlin.fir.symbols.SymbolInternals
import org.jetbrains.kotlin.fir.visitors.FirVisitorVoid
import java.util.Collections
import java.util.WeakHashMap

/**
 * Checks the text of every `rules(text)`, `module += text` and `+text` of an [io.kasp.AspModule]: see
 * [StatementChecks] for what is checked.
 */
internal class ModuleTextChecker(private val diagnostics: KaspDiagnostics) : FirFunctionCallChecker(MppCheckerKind.Common) {
    /** For each file, whether one of its module texts ends inside a statement. */
    private val openFiles: MutableMap<FirFile, Boolean> = Collections.synchronizedMap(WeakHashMap())

    context(context: CheckerContext, reporter: DiagnosticReporter)
    override fun check(expression: FirFunctionCall) {
        try {
            val text = moduleText(expression, context.session) ?: return
            val boundsKnown = !fileHasOpenText(context)
            for (finding in StatementChecks.check(text, boundsKnown)) {
                reporter.reportOn(KtOffsetsOnlySourceElement(finding.start, finding.end), diagnostics.factories.getValue(finding.kind), finding.message)
            }
        } catch (e: LinkageError) {
            failed(expression, e)
        } catch (e: RuntimeException) {
            failed(expression, e)
        }
    }

    context(context: CheckerContext, reporter: DiagnosticReporter)
    private fun failed(expression: FirFunctionCall, e: Throwable) {
        val source = expression.source ?: return
        reporter.reportOn(source, diagnostics.factories.getValue(Kind.FAILED), "kasp-check could not check this text: $e")
    }

    /**
     * Whether a module text in the file of [context] ends inside a statement. Then any other text in the file
     * may continue that statement, and where its statements start and end is unknown.
     */
    @OptIn(SymbolInternals::class)
    private fun fileHasOpenText(context: CheckerContext): Boolean {
        val file = context.containingFileSymbol?.fir ?: return true
        return openFiles.getOrPut(file) {
            var open = false
            file.accept(object : FirVisitorVoid() {
                override fun visitElement(element: FirElement) {
                    if (!open) element.acceptChildren(this)
                }

                override fun visitFunctionCall(functionCall: FirFunctionCall) {
                    val text = moduleText(functionCall, context.session)
                    if (text != null && StatementChecks.endsInsideStatement(text)) open = true
                    visitElement(functionCall)
                }
            })
            open
        }
    }

    private companion object {
        val TEXT_CALLS = setOf("rules", "plusAssign", "unaryPlus")

        /** The text that [call] adds to a module, if it is one of the module's text calls. */
        fun moduleText(call: FirFunctionCall, session: FirSession): AspText? {
            val id = call.calleeReference.toResolvedCallableSymbol()?.callableId ?: return null
            val name = id.callableName.asString()
            if (id.classId?.asString() != "io/kasp/AspModule" || name !in TEXT_CALLS) return null
            val argument = (if (name == "unaryPlus") call.extensionReceiver else call.arguments.singleOrNull()) ?: return null
            return TextExtraction(session).text(argument)
        }
    }
}
