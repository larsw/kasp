package io.kasp.check.fir

import io.kasp.check.Kind
import org.jetbrains.kotlin.com.intellij.psi.PsiElement
import org.jetbrains.kotlin.compiler.plugin.CompilerPluginRegistrar
import org.jetbrains.kotlin.compiler.plugin.ExperimentalCompilerApi
import org.jetbrains.kotlin.diagnostics.KtDiagnosticFactory1
import org.jetbrains.kotlin.diagnostics.KtDiagnosticFactoryToRendererMap
import org.jetbrains.kotlin.diagnostics.KtDiagnosticsContainer
import org.jetbrains.kotlin.diagnostics.Severity
import org.jetbrains.kotlin.diagnostics.SourceElementPositioningStrategies
import org.jetbrains.kotlin.diagnostics.rendering.BaseDiagnosticRendererFactory
import org.jetbrains.kotlin.diagnostics.rendering.CommonRenderers
import org.jetbrains.kotlin.fir.FirSession
import org.jetbrains.kotlin.fir.analysis.checkers.expression.ExpressionCheckers
import org.jetbrains.kotlin.fir.analysis.checkers.expression.FirFunctionCallChecker
import org.jetbrains.kotlin.fir.analysis.extensions.FirAdditionalCheckersExtension
import org.jetbrains.kotlin.fir.extensions.FirExtensionRegistrar
import org.jetbrains.kotlin.fir.extensions.FirExtensionRegistrarAdapter

/** Registers the checks with the compiler's front end (K2, FIR). */
@OptIn(ExperimentalCompilerApi::class)
internal object FirSetup {
    fun register(storage: CompilerPluginRegistrar.ExtensionStorage, warningsOnly: Boolean) {
        val diagnostics = KaspDiagnostics(warningsOnly)
        with(storage) { FirExtensionRegistrarAdapter.registerExtension(KaspFirRegistrar(diagnostics)) }
    }
}

private class KaspFirRegistrar(private val diagnostics: KaspDiagnostics) : FirExtensionRegistrar() {
    override fun ExtensionRegistrarContext.configurePlugin() {
        +{ session: FirSession -> KaspCheckers(session, diagnostics) }
        registerDiagnosticContainers(diagnostics)
    }
}

private class KaspCheckers(session: FirSession, diagnostics: KaspDiagnostics) : FirAdditionalCheckersExtension(session) {
    override val expressionCheckers: ExpressionCheckers = object : ExpressionCheckers() {
        override val functionCallCheckers: Set<FirFunctionCallChecker> = setOf(ModuleTextChecker(session, diagnostics))
    }
}

/**
 * One diagnostic per [Kind], named as the kind says, so that `@Suppress("KASP_UNSAFE_RULE")` silences one kind.
 * Errors, unless [warningsOnly]; the kinds that are warnings stay warnings.
 */
internal class KaspDiagnostics(warningsOnly: Boolean) : KtDiagnosticsContainer() {
    private val renderers = Renderers()

    val factories: Map<Kind, KtDiagnosticFactory1<String>> = Kind.entries.associateWith { kind ->
        val severity = if (kind.warning || warningsOnly) Severity.WARNING else Severity.ERROR
        KtDiagnosticFactory1(kind.diagnostic, severity, SourceElementPositioningStrategies.DEFAULT, PsiElement::class, renderers)
    }

    override fun getRendererFactory(): BaseDiagnosticRendererFactory = renderers

    private inner class Renderers : BaseDiagnosticRendererFactory() {
        override val MAP: KtDiagnosticFactoryToRendererMap by KtDiagnosticFactoryToRendererMap("kasp-check") { map ->
            factories.forEach { (kind, factory) -> map.put(factory, "{0} [${kind.diagnostic}]", CommonRenderers.STRING) }
        }
    }
}
