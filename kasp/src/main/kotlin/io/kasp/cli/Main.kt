package io.kasp.cli

import arrow.core.Either
import arrow.core.raise.Raise
import arrow.core.raise.context.ensure
import arrow.core.raise.context.ensureNotNull
import arrow.core.raise.context.raise
import arrow.core.raise.context.withError
import arrow.core.raise.either
import io.kasp.Kasp
import io.kasp.KaspError
import io.kasp.Optimization
import io.kasp.OptimizationStrategy
import io.kasp.SolveMonitor
import io.kasp.SolveOptions
import io.kasp.ground.GroundParallelism
import io.kasp.groundText
import arrow.core.Some
import arrow.core.getOrElse
import io.kasp.syntax.IncludeResolver
import io.kasp.syntax.ProgramSource
import io.kasp.syntax.Term
import io.kasp.syntax.parseProgram
import io.kasp.syntax.parseTerm
import java.io.File
import java.nio.file.Path
import java.io.PrintStream
import kotlin.system.exitProcess

private const val USAGE = """usage: kasp [options] [file...]

Computes the answer sets of an ASP program (ASP-Core-2 syntax, with DLV's `v` disjunction).
Files are concatenated; with no file (or `-`) the program is read from standard input.
`#include "file".` reads a file relative to the including file (or the working directory).

options:
  -n, --models N       number of answer sets to print (0 = all, default 1)
  -c, --const NAME=T   define a constant (overrides #const in the program)
  --opt-mode MODE      optimal (default), improving or ignore
  --opt-strategy S     how the optimum is found: core (core-guided, default) or
                       bb (branch and bound); improving always uses bb
  -t, --threads N      threads (default 1). With more, rules with large joins are
                       grounded in parallel (the ground program is the same), one
                       answer set or the optimum is searched by a portfolio of
                       engines (the first to finish wins, so the answer set shown
                       can differ between runs), and several answer sets are
                       enumerated in parallel, in no fixed order. Memory grows
                       with N; the speed-up is at most N
  --ground-threads N   grounding threads (default: as many as -t). The ground
                       program is the same for every N, so with -t 1 the answer
                       sets come in the same order as on one thread
  --stats              write solver statistics to standard error after solving
  --ground             print the simplified ground program instead of solving
  -h, --help           show this help

exit status: 0 on success (satisfiable or not), 1 on errors in the program, 2 on usage errors"""

/** Parsed command line. */
internal data class Command(
    val files: List<String> = emptyList(),
    val models: Int = 1,
    val constants: Map<String, Term> = emptyMap(),
    val optimization: Optimization = Optimization.OPTIMAL,
    val strategy: OptimizationStrategy = SolveOptions().optimizationStrategy,
    val ground: Boolean = false,
    val stats: Boolean = false,
    val threads: Int = 1,
    /** Grounding threads; 0 for as many as [threads]. */
    val groundingThreads: Int = 0,
    val help: Boolean = false,
)

internal fun parseArguments(args: List<String>): Either<String, Command> = either { parseArguments(Command(), args) }

context(_: Raise<String>)
private tailrec fun parseArguments(command: Command, args: List<String>): Command {
    val arg = args.firstOrNull() ?: return command
    val rest = args.drop(1)
    val (name, inline) = if (arg.startsWith("--") && '=' in arg) arg.substringBefore('=') to arg.substringAfter('=') else arg to null

    /** Applies the option's value (inline after `=`, or the next argument) and drops what it consumed. */
    fun withValue(update: (String) -> Command): Pair<Command, List<String>> =
        if (inline != null) update(inline) to rest
        else update(ensureNotNull(rest.firstOrNull()) { "option $name needs a value" }) to rest.drop(1)

    val (next, remaining) = when (name) {
        "-h", "--help" -> command.copy(help = true) to rest
        "--ground" -> command.copy(ground = true) to rest
        "--stats" -> command.copy(stats = true) to rest
        "-n", "--models" -> withValue { value ->
            val n = value.toIntOrNull()
            ensure(n != null && n >= 0) { "$name expects a non-negative number" }
            command.copy(models = n)
        }
        "-t", "--threads" -> withValue { value ->
            val n = value.toIntOrNull()
            ensure(n != null && n >= 1) { "$name expects a positive number" }
            command.copy(threads = n)
        }
        "--ground-threads" -> withValue { value ->
            val n = value.toIntOrNull()
            ensure(n != null && n >= 1) { "$name expects a positive number" }
            command.copy(groundingThreads = n)
        }
        "-c", "--const" -> withValue { definition ->
            ensure('=' in definition) { "$name expects NAME=TERM" }
            val term = withError({ e: KaspError -> e.message }) { parseTerm(definition.substringAfter('=')) }
            command.copy(constants = command.constants + (definition.substringBefore('=').trim() to term))
        }
        "--opt-mode" -> withValue { value ->
            val mode = value.lowercase()
            val optimization = ensureNotNull(Optimization.entries.firstOrNull { it.name.lowercase() == mode }) {
                "unknown optimization mode '$mode'"
            }
            command.copy(optimization = optimization)
        }
        "--opt-strategy" -> withValue { value ->
            val strategy = when (value.lowercase()) {
                "bb" -> OptimizationStrategy.BRANCH_AND_BOUND
                "core" -> OptimizationStrategy.CORE_GUIDED
                else -> raise("unknown optimization strategy '$value' (expected bb or core)")
            }
            command.copy(strategy = strategy)
        }
        else -> {
            ensure(arg == "-" || !arg.startsWith("-")) { "unknown option $arg" }
            command.copy(files = command.files + arg) to rest
        }
    }
    return parseArguments(next, remaining)
}

/** Runs the command and returns the exit status. */
internal fun run(command: Command, out: PrintStream, err: PrintStream, stdin: () -> String): Int {
    if (command.help) {
        out.println(USAGE)
        return 0
    }
    val sources = try {
        if (command.files.isEmpty()) {
            listOf(ProgramSource(stdin()))
        } else {
            command.files.map { if (it == "-") ProgramSource(stdin()) else ProgramSource(File(it).readText(), Some(Path.of(it))) }
        }
    } catch (e: java.io.IOException) {
        err.println("kasp: ${e.message}")
        return 1
    }
    val program = either { parseProgram(sources, command.constants, IncludeResolver.FILES) }.getOrElse { return report(it, err) }
    val monitor = SolveMonitor()
    val options = SolveOptions(command.models, command.optimization, command.constants, monitor, command.strategy, command.threads, command.groundingThreads)
    if (command.ground) {
        return either { groundText(program, GroundParallelism(options.groundingThreadCount)) }.fold({ report(it, err) }) { out.println(it); 0 }
    }
    return either { Kasp.solve(program, options = options) }.fold({ report(it, err) }) { answers -> answers.use {
        // Answer sets are printed as they are found, so the enumeration stays lazy.
        val (count, optimized) = answers.fold(0 to false) { (count, optimized), answer ->
            out.println("Answer: ${count + 1}")
            out.println(answer.atoms.map { it.toString() }.sorted().joinToString(" "))
            if (answer.cost.isNotEmpty()) {
                out.println("Optimization: ${answer.cost.joinToString(" ") { it.value.toString() }}")
            }
            count + 1 to (optimized || answer.cost.isNotEmpty())
        }
        out.println(if (count == 0) "UNSATISFIABLE" else "SATISFIABLE")
        if (optimized && command.optimization == Optimization.OPTIMAL) out.println("OPTIMUM FOUND")
        out.println("Models: $count")
        if (command.stats) monitor.statistics().onSome { err.println(it) }
        0
    } }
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
