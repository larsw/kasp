package io.kasp.check.fir

import org.jetbrains.kotlin.cli.common.messages.CompilerMessageSeverity
import org.jetbrains.kotlin.cli.common.messages.MessageCollector
import org.jetbrains.kotlin.compiler.plugin.AbstractCliOption
import org.jetbrains.kotlin.compiler.plugin.CliOption
import org.jetbrains.kotlin.compiler.plugin.CliOptionProcessingException
import org.jetbrains.kotlin.compiler.plugin.CommandLineProcessor
import org.jetbrains.kotlin.compiler.plugin.CompilerPluginRegistrar
import org.jetbrains.kotlin.compiler.plugin.ExperimentalCompilerApi
import org.jetbrains.kotlin.config.CompilerConfiguration
import org.jetbrains.kotlin.config.CompilerConfigurationKey
import org.jetbrains.kotlin.config.KotlinCompilerVersion
import java.util.Properties

/** The plug-in's id, for its options: `-P plugin:io.kasp.check:severity=warning`. */
internal const val PLUGIN_ID: String = "io.kasp.check"

internal val SEVERITY: CompilerConfigurationKey<String> = CompilerConfigurationKey.create("kasp-check severity")

internal val VERSION_WARNING: CompilerConfigurationKey<String> = CompilerConfigurationKey.create("kasp-check versionWarning")

/**
 * The entry point of kasp-check, found by the compiler through `META-INF/services`. It registers the checks
 * only under the Kotlin version it was built for: the compiler's API for plug-ins changes between releases,
 * and under another version the plug-in gives a warning and checks nothing, instead of failing the
 * compilation. Nothing here may refer to the classes of the compiler's front end, which differ between
 * versions; those are in [FirSetup], loaded only after the check.
 */
@OptIn(ExperimentalCompilerApi::class)
public class KaspCheckRegistrar : CompilerPluginRegistrar() {
    override val pluginId: String get() = PLUGIN_ID

    override val supportsK2: Boolean get() = true

    override fun ExtensionStorage.registerExtensions(configuration: CompilerConfiguration) {
        val running = KotlinCompilerVersion.VERSION
        val built = builtFor()
        if (running != built) {
            if (configuration.get(VERSION_WARNING) == "false") return
            warn(configuration, "kasp-check $KASP_VERSION is built for Kotlin $built and is switched off under Kotlin $running: ASP text is not checked")
            return
        }
        try {
            FirSetup.register(this, warningsOnly = configuration.get(SEVERITY) == "warning")
        } catch (e: LinkageError) {
            warn(configuration, "kasp-check is switched off, it does not fit this compiler: $e")
        }
    }

    /**
     * Reports a warning through the compiler's message collector, found by reflection: its key has moved
     * between Kotlin versions, and this runs under any of them.
     */
    private fun warn(configuration: CompilerConfiguration, message: String) {
        val collector = KEYS.firstNotNullOfOrNull { (owner, field) ->
            runCatching {
                @Suppress("UNCHECKED_CAST")
                val key = Class.forName(owner, true, javaClass.classLoader).getField(field).get(null) as CompilerConfigurationKey<Any>
                configuration.get(key) as? MessageCollector
            }.getOrNull()
        }
        try {
            if (collector != null) return collector.report(CompilerMessageSeverity.WARNING, message, null)
        } catch (_: LinkageError) {
        }
        System.err.println("warning: $message")
    }

    private companion object {
        val properties: Properties = Properties().apply {
            KaspCheckRegistrar::class.java.getResourceAsStream("/io/kasp/check/kasp-check.properties")?.use { load(it) }
        }

        val KEYS = listOf(
            "org.jetbrains.kotlin.config.CommonConfigurationKeys" to "MESSAGE_COLLECTOR_KEY",
            "org.jetbrains.kotlin.cli.common.CLIConfigurationKeys" to "MESSAGE_COLLECTOR_KEY",
        )

        fun builtFor(): String = properties.getProperty("kotlin.version", "unknown")

        val KASP_VERSION: String get() = properties.getProperty("version", "")
    }
}

/**
 * The options of kasp-check: `severity=warning` reports every finding as a warning instead of an error, and
 * `versionWarning=false` switches the plug-in off without a warning under a Kotlin version it was not built
 * for (that warning has no place in the source, so `@Suppress` cannot reach it).
 */
@OptIn(ExperimentalCompilerApi::class)
public class KaspCheckCommandLineProcessor : CommandLineProcessor {
    override val pluginId: String get() = PLUGIN_ID

    override val pluginOptions: Collection<AbstractCliOption> = listOf(
        CliOption("severity", "error|warning", "Report the findings as errors (the default) or as warnings", required = false),
        CliOption("versionWarning", "true|false", "Warn when switched off under another Kotlin version (the default)", required = false),
    )

    override fun processOption(option: AbstractCliOption, value: String, configuration: CompilerConfiguration) {
        when (option.optionName) {
            "severity" -> {
                if (value != "error" && value != "warning") throw CliOptionProcessingException("kasp-check: severity must be error or warning, not '$value'")
                configuration.put(SEVERITY, value)
            }
            "versionWarning" -> {
                if (value != "true" && value != "false") throw CliOptionProcessingException("kasp-check: versionWarning must be true or false, not '$value'")
                configuration.put(VERSION_WARNING, value)
            }
            else -> throw CliOptionProcessingException("kasp-check: unknown option ${option.optionName}")
        }
    }
}
