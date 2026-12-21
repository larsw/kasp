package io.kasp.syntax

import arrow.core.Either
import arrow.core.None
import arrow.core.Option
import arrow.core.Some
import arrow.core.getOrElse
import arrow.core.left
import arrow.core.raise.Raise
import arrow.core.raise.withError
import io.kasp.KaspError
import java.nio.file.Files
import java.nio.file.Path

/** Program text, and the file it was read from if any: `#include` resolves names relative to that file. */
public data class ProgramSource(val text: String, val file: Option<Path> = None)

/** Reads the files named by `#include "name".` directives. */
public fun interface IncludeResolver {
    /** The source of the file [name] included by [from], or a message saying why it cannot be read. */
    public fun resolve(name: String, from: ProgramSource): Either<String, ProgramSource>

    public companion object {
        /** Rejects every `#include`: for text that does not come from a file. */
        public val NONE: IncludeResolver = IncludeResolver { _, _ ->
            "the program text has no file to resolve the name against (parse with IncludeResolver.FILES to read files)".left()
        }

        /**
         * Reads files from the file system. A relative name is resolved against the directory of the
         * including file, or the working directory for text that does not come from a file. Files are
         * read as UTF-8; malformed bytes become replacement characters, as in the files given on the
         * command line.
         */
        public val FILES: IncludeResolver = IncludeResolver { name, from ->
            Either.catch {
                val base = from.file.map { it.toAbsolutePath().parent }.getOrElse { Path.of("").toAbsolutePath() }
                val path = base.resolve(name).normalize()
                ProgramSource(String(Files.readAllBytes(path), Charsets.UTF_8), Some(path))
            }.mapLeft { e -> "${e::class.simpleName}: ${e.message}" }
        }
    }
}

/**
 * The sources of one program as they are read: statements and `#const` declarations of every
 * source, and the files read so far. Each file is read once, as with clingo: a file included again
 * (also by a cycle of includes) is skipped.
 */
internal class ParseUnit(private val includes: IncludeResolver) {
    private val statements = ArrayList<Statement>()
    private val constants = LinkedHashMap<String, Term>()
    private val files = HashSet<Path>()
    private var pooled = false

    /** A copy that can read further sources without changing this one. */
    fun copy(): ParseUnit = ParseUnit(includes).also {
        it.statements += statements
        it.constants += constants
        it.files += files
        it.pooled = pooled
    }

    /** Reads [source] and, after it, the files it includes, each at the position of its directive. */
    context(raise: Raise<KaspError>)
    fun read(source: ProgramSource) {
        source.file.onSome { files.add(it.toAbsolutePath().normalize()) }
        val items = raise.withError({ e: KaspError -> e.locatedIn(source) }) {
            val parser = Parser(Lexer(source.text, this).tokenize(), this)
            parser.items(constants).also { if (parser.firstPool != null) pooled = true }
        }
        for (item in items) when (item) {
            is Item.Read -> statements += item.statement
            is Item.Include -> {
                val included = includes.resolve(item.name, source).getOrElse { reason ->
                    val error = KaspError.ParseError(item.directive.line, item.directive.col, "cannot include ${Term.quote(item.name)}: $reason")
                    raise.raise(error.locatedIn(source))
                }
                val file = included.file.map { it.toAbsolutePath().normalize() }
                if (file.isNone() || file.getOrNull() !in files) read(included)
            }
        }
    }

    /** The program, with [overrides] taking precedence over the `#const` declarations read. */
    fun program(overrides: Map<String, Term>): Program {
        val all = constants + overrides
        val substituted = if (all.isEmpty()) statements else statements.map { it.mapTerms(substitution(all)) }
        return Program(if (pooled) substituted.flatMap { it.unpool() } else substituted)
    }

    /** The literals of [text], a rule body or nothing, with the constants that [program] would use. */
    context(raise: Raise<KaspError>)
    fun body(text: String, overrides: Map<String, Term>): List<Literal> {
        val literals = Parser(Lexer(text, raise).tokenize(), raise).singleBody()
        return literals.map { it.mapTerms(substitution(constants + overrides)) }
    }

    private fun substitution(values: Map<String, Term>): (Term) -> Term = { t -> if (t is Term.Sym) values[t.name] ?: t else t }

    /** A parse error in a file says which file it is in. */
    private fun KaspError.locatedIn(source: ProgramSource): KaspError = when {
        this is KaspError.ParseError && source.file is Some -> copy(detail = "$detail (in ${source.file.value})")
        else -> this
    }
}
