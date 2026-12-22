package io.kasp.check

import org.jetbrains.kotlin.cli.common.ExitCode
import org.jetbrains.kotlin.cli.common.arguments.K2JVMCompilerArguments
import org.jetbrains.kotlin.cli.common.arguments.parseCommandLineArguments
import org.jetbrains.kotlin.cli.common.messages.CompilerMessageSeverity
import org.jetbrains.kotlin.cli.common.messages.CompilerMessageSourceLocation
import org.jetbrains.kotlin.cli.common.messages.MessageCollector
import org.jetbrains.kotlin.cli.jvm.K2JVMCompiler
import org.jetbrains.kotlin.config.Services
import java.io.File
import java.nio.file.Files

/** A diagnostic of a compilation: where and what. [name] is the kasp-check diagnostic, if it is one. */
data class Diagnostic(val severity: CompilerMessageSeverity, val file: String, val line: Int, val column: Int, val message: String) {
    val name: String? get() = NAME.find(message)?.groupValues?.get(1)
    val isError: Boolean get() = severity.isError

    override fun toString(): String = "${File(file).name}:$line:$column ${severity.presentableName} $message"

    private companion object {
        val NAME = Regex("""\[(KASP_\w+)]$""")
    }
}

/** Compiles Kotlin sources in this JVM with kasp-check as a compiler plug-in. */
object Compiler {
    private val pluginClasses: String = System.getProperty("kasp.check.classes") ?: "target/classes"

    /** The test class path without the compiler itself: what the compiled sources can use. */
    val classpath: List<String> = System.getProperty("java.class.path").split(File.pathSeparator).filterNot { entry ->
        listOf("kotlin-compiler-embeddable", "kotlin-daemon-embeddable", "trove4j", "jacoco").any { it in entry }
    }

    /**
     * Compiles [sources] (file name to text) and returns all diagnostics with a location. [options] are
     * further compiler arguments; [plugin] = false compiles without kasp-check. The classes go to [output], if
     * given, else they are deleted.
     */
    fun compile(
        sources: Map<String, String>,
        options: List<String> = emptyList(),
        plugin: Boolean = true,
        files: List<File> = emptyList(),
        output: File? = null,
    ): List<Diagnostic> {
        val dir = Files.createTempDirectory("kasp-check").toFile()
        try {
            val written = sources.map { (name, text) -> File(dir, name).apply { parentFile.mkdirs(); writeText(text) } }
            val diagnostics = ArrayList<Diagnostic>()
            val unlocated = ArrayList<String>()
            val collector = object : MessageCollector {
                override fun clear() = Unit
                override fun hasErrors(): Boolean = diagnostics.any { it.isError }
                override fun report(severity: CompilerMessageSeverity, message: String, location: CompilerMessageSourceLocation?) {
                    if (location != null) {
                        diagnostics += Diagnostic(severity, location.path, location.line, location.column, message)
                    } else if (severity.isError || severity == CompilerMessageSeverity.WARNING) {
                        unlocated += "$severity $message"
                    }
                }
            }
            val args = listOf(
                "-classpath", classpath.joinToString(File.pathSeparator),
                "-d", (output ?: File(dir, "out")).path,
                "-no-stdlib", "-no-reflect", "-jvm-target", "21",
                "-opt-in=io.kasp.KaspInternalApi",
            ) + (if (plugin) listOf("-Xplugin=$pluginClasses") else emptyList()) + options + (written + files).map { it.path }
            val arguments = K2JVMCompilerArguments().also { parseCommandLineArguments(args, it) }
            val code = K2JVMCompiler().exec(collector, Services.EMPTY, arguments)
            check(code == ExitCode.OK || diagnostics.any { it.isError }) { "compilation failed without a located error ($code): $unlocated" }
            check(unlocated.none { it.startsWith("ERROR") || it.startsWith("EXCEPTION") }) { unlocated.joinToString("\n") }
            lastUnlocated = unlocated
            return diagnostics
        } finally {
            dir.deleteRecursively()
        }
    }

    /** The diagnostics without a location of the last compilation (such as the plug-in's own warnings). */
    var lastUnlocated: List<String> = emptyList()
        private set
}
