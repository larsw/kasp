package io.kasp.cli

import arrow.core.Either
import arrow.core.raise.either
import arrow.core.raise.ensure
import io.kasp.Kasp
import io.kasp.KaspError
import io.kasp.Optimization
import io.kasp.SolveOptions
import io.kasp.syntax.Term
import io.kasp.syntax.parseTerm
import java.io.File
import java.io.PrintStream
import kotlin.system.exitProcess

private const val USAGE = """usage: kasp [options] [file...]

Computes the answer sets of an ASP program (ASP-Core-2 syntax, with DLV's `v` disjunction).
Files are concatenated; with no file (or `-`) the program is read from standard input.

options:
  -n, --models N       number of answer sets to print (0 = all, default 1)
  -c, --const NAME=T   define a constant (overrides #const in the program)
  --opt-mode MODE      optimal (default), improving or ignore
  --ground             print the simplified ground program instead of solving
  -h, --help           show this help

exit status: 0 on success (satisfiable or not), 1 on errors in the program, 2 on usage errors"""

/** Parsed command line. */
internal data class Command(
    val files: List<String> = emptyList(),
    val models: Int = 1,
    val constants: Map<String, Term> = emptyMap(),
    val optimization: Optimization = Optimization.OPTIMAL,
    val ground: Boolean = false,
    val help: Boolean = false,
)

internal fun parseArguments(args: List<String>): Either<String, Command> = either {
    var command = Command()
    val rest = args.iterator()
    fun value(option: String): String {
        ensure(rest.hasNext()) { "option $option needs a value" }
        return rest.next()
    }
    while (rest.hasNext()) {
        val arg = rest.next()
        val (name, inline) = if (arg.startsWith("--") && '=' in arg) arg.substringBefore('=') to arg.substringAfter('=') else arg to null
        when (name) {
            "-h", "--help" -> command = command.copy(help = true)
            "--ground" -> command = command.copy(ground = true)
            "-n", "--models" -> {
                val n = (inline ?: value(name)).toIntOrNull()
                ensure(n != null && n >= 0) { "$name expects a non-negative number" }
                command = command.copy(models = n)
            }
            "-c", "--const" -> {
                val definition = inline ?: value(name)
                ensure('=' in definition) { "$name expects NAME=TERM" }
                val term = parseTerm(definition.substringAfter('=')).mapLeft { it.message }.bind()
                command = command.copy(constants = command.constants + (definition.substringBefore('=').trim() to term))
            }
            "--opt-mode" -> {
                val mode = (inline ?: value(name)).lowercase()
                val optimization = Optimization.entries.firstOrNull { it.name.lowercase() == mode }
                ensure(optimization != null) { "unknown optimization mode '$mode'" }
                command = command.copy(optimization = optimization)
            }
            else -> {
                ensure(arg == "-" || !arg.startsWith("-")) { "unknown option $arg" }
                command = command.copy(files = command.files + arg)
            }
        }
    }
    command
}

/** Runs the command and returns the exit status. */
internal fun run(command: Command, out: PrintStream, err: PrintStream, stdin: () -> String): Int {
    if (command.help) {
        out.println(USAGE)
        return 0
    }
    val text = try {
        if (command.files.isEmpty()) stdin() else command.files.joinToString("\n") { if (it == "-") stdin() else File(it).readText() }
    } catch (e: java.io.IOException) {
        err.println("kasp: ${e.message}")
        return 1
    }
    if (command.ground) {
        return Kasp.ground(text, command.constants).fold({ report(it, err) }) { out.println(it); 0 }
    }
    val options = SolveOptions(command.models, command.optimization, command.constants)
    return Kasp.solve(text, options).fold({ report(it, err) }) { answers ->
        var count = 0
        var optimum = false
        for (answer in answers) {
            count++
            out.println("Answer: $count")
            out.println(answer.atoms.map { it.toString() }.sorted().joinToString(" "))
            if (answer.cost.isNotEmpty()) {
                out.println("Optimization: ${answer.cost.joinToString(" ") { it.value.toString() }}")
                optimum = command.optimization == Optimization.OPTIMAL
            }
        }
        out.println(if (count == 0) "UNSATISFIABLE" else "SATISFIABLE")
        if (optimum) out.println("OPTIMUM FOUND")
        out.println("Models: $count")
        0
    }
}

private fun report(error: KaspError, err: PrintStream): Int {
    err.println("kasp: ${error.message}")
    return 1
}

public fun main(args: Array<String>) {
    val status = parseArguments(args.toList()).fold(
        { message ->
            System.err.println("kasp: $message\n\n$USAGE")
            2
        },
        { command -> run(command, System.out, System.err) { System.`in`.bufferedReader().readText() } },
    )
    exitProcess(status)
}
