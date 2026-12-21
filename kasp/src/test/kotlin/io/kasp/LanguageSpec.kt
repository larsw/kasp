package io.kasp

import arrow.core.Some
import arrow.core.left
import arrow.core.raise.either
import arrow.core.right
import io.kasp.syntax.IncludeResolver
import io.kasp.syntax.ProgramSource
import io.kasp.syntax.parseProgram
import io.kasp.syntax.parseTerm
import io.kotest.engine.spec.tempdir
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldStartWith
import io.kotest.matchers.types.shouldBeInstanceOf
import java.nio.file.Path

/**
 * Language features beyond the core of ASP-Core-2 (issue #16). Expected answer sets were checked
 * against clingo 5.6.2.
 */
internal class LanguageSpec : FunSpec({

    fun parsed(text: String): String = kasp { Kasp.parse(text) }.toString()

    context("pools") {
        test("a pool in a fact or rule head stands for one rule per alternative") {
            parsed("p(1;2;3).") shouldBe "p(1).\np(2).\np(3)."
            parsed("p(X;Y) :- q(X,Y).") shouldBe "p(X) :- q(X,Y).\np(Y) :- q(X,Y)."
        }

        test("a pool separates whole argument vectors") {
            parsed("p(1,2;3).") shouldBe "p(1,2).\np(3)."
            parsed("p(a,(1,2;3)).") shouldBe "p(a,(1,2)).\np(a,3)."
            parsed("p((1;2)).") shouldBe "p(1).\np(2)."
        }

        test("pools in nested terms and arithmetic expand to every combination") {
            parsed("p(f(1;2),g(a;b)).") shouldBe "p(f(1),g(a)).\np(f(1),g(b)).\np(f(2),g(a)).\np(f(2),g(b))."
            answers("h(X) :- X = (1;2) + (10;20).") shouldBe setOf("h(11) h(12) h(21) h(22)")
        }

        test("a pool in a body literal stands for a disjunction of bodies, also under negation") {
            answers("r(2). b :- r(1;2).") shouldBe setOf("b r(2)")
            // As in gringo: `not q(1;2)` is `not q(1)` or `not q(2)`, one rule each.
            answers("q(1). a :- not q(1;2).") shouldBe setOf("a q(1)")
            answers("q(1). q(2). a :- not q(1;2).") shouldBe setOf("q(1) q(2)")
            answers("k :- 1 < (2;0).") shouldBe setOf("k")
        }

        test("a pool in a disjunctive head gives one disjunctive rule per alternative") {
            answers("x | p(5;6).") shouldBe setOf("x", "p(5) p(6)")
        }

        test("a pool in a choice element gives one element per alternative") {
            answers("1 { c(7;8) } 1.") shouldBe setOf("c(7)", "c(8)")
            answers("q(1). q(2). { c(X) : q(X;Y), q(X), Y = 2 }.").size shouldBe 4
        }

        test("a pool in an aggregate element gives one element per alternative") {
            answers("q(1). s(N) :- N = #sum{ (1;2) : q(1) }.") shouldBe setOf("q(1) s(3)")
            answers("q(1). q(3). c(N) :- N = #count{ X,Y : q(X), Y = (1;2) }.") shouldBe setOf("c(4) q(1) q(3)")
            answers("q(1). q(3). c(N) :- N = #count{ X : q(X;Y), q(X), Y = 3 }.") shouldBe setOf("c(2) q(1) q(3)")
        }

        test("a pool in a weak constraint gives one weak constraint per alternative, counted once per tuple") {
            costedAnswerList("q(1). q(3). :~ q(1;3). [1@1]", SolveOptions(models = 0)) shouldBe listOf("q(1) q(3)" to mapOf(1L to 1L))
        }

        test("an unpooled rule is checked for safety on its own") {
            either { Kasp.solve("q(1). p(X;Y) :- q(X).") }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>()
        }

        test("a pool is not a single term") {
            either { parseTerm("(1;2)") }.shouldBeLeft().message shouldStartWith "parse error at 1:3: "
        }

        test("constants are substituted before unpooling") {
            parsed("#const n = 3. p(1;n).") shouldBe "p(1).\np(3)."
        }

        test("a constant cannot be a pool, as in clingo") {
            either { Kasp.parse("#const n = (1;2). p(n).") }.shouldBeLeft().message shouldBe
                "parse error at 1:14: a pool (';') is not allowed in a #const value"
            either { Kasp.parse("p(1;2). #const n = f(1;2).") }.shouldBeLeft().message shouldBe
                "parse error at 1:23: a pool (';') is not allowed in a #const value"
        }
    }

    context("absolute value") {
        test("|X| is the absolute value of an integer expression, nested or not") {
            answers("q(1). q(7). q(-3). e(Y) :- q(X), Y = |X-5|.") shouldBe setOf("e(2) e(4) e(8) q(-3) q(1) q(7)")
            answers("e(|-3|). f(| |-4| - 9 |). g(|2*(-3)|+1).") shouldBe setOf("e(3) f(5) g(7)")
        }

        test("absolute values in comparisons, aggregates and intervals") {
            answers("q(1). q(7). q(-3). m(X) :- q(X), |X| = 3. d(X,Y) :- q(X), q(Y), |X-Y| > 9.") shouldBe
                setOf("d(-3,7) d(7,-3) m(-3) q(-3) q(1) q(7)")
            answers("q(1). q(-3). s(S) :- S = #sum{ |X|,X : q(X) }.") shouldBe setOf("q(-3) q(1) s(4)")
            answers("i(|-2..1|).") shouldBe setOf("i(0) i(1) i(2)")
        }

        test("the bar of a disjunctive head is not an absolute value") {
            parsed("a(|X|) | b(X) :- q(X).") shouldBe "a(|X|) | b(X) :- q(X)."
            answers("q(-3). a(|X|) | b(X) :- q(X).") shouldBe setOf("a(3) q(-3)", "b(-3) q(-3)")
        }

        test("an absolute value may be a choice bound; the position of a bar tells it from a disjunction") {
            // Checked with clingo 5.8.3.
            answers("| |-2| - 1 | { a ; b ; c } |-2|.") shouldBe setOf("a", "b", "c", "a b", "a c", "b c")
            answers("{ a ; b } = |-1|.") shouldBe setOf("a", "b")
            answers("|-1| <= { a ; b } < |-3|.") shouldBe setOf("a", "b", "a b")
            answers("n(-2). |N| { a ; b ; c } :- n(N).") shouldBe setOf("a b n(-2)", "a c n(-2)", "b c n(-2)", "a b c n(-2)")
            answers("p(1). q(|-1|) | r :- p(1).") shouldBe setOf("p(1) q(1)", "p(1) r")
            parsed("|X| { a ; b } :- X = -1.") shouldBe "|X|<={a;b} :- X=-1."
        }

        test("the absolute value of a non-integer is undefined") {
            answers("q(a). e(|X|) :- q(X).") shouldBe setOf("q(a)")
        }

        test("a variable inside an absolute value is not bound by matching") {
            either { Kasp.solve("q(3). p(X) :- q(|X|).") }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>()
        }

        test("an absolute value must be closed") {
            either { Kasp.parse("p(|X).") }.shouldBeLeft().message shouldBe "parse error at 1:5: expected '|' closing the absolute value but found ')'"
        }
    }

    context("#include") {
        /** An in-memory file system: the include resolver of a library user who keeps programs elsewhere. */
        fun resolver(files: Map<String, String>) = IncludeResolver { name, _ ->
            files[name]?.let { ProgramSource(it, Some(Path.of(name))).right() } ?: "no such program".left()
        }

        test("text without a file cannot include, unless an include resolver is given") {
            either { Kasp.parse("a.\n#include \"b.lp\".") }.shouldBeLeft().message shouldBe
                "parse error at 2:1: cannot include \"b.lp\": the program text has no file to resolve the name against " +
                "(parse with IncludeResolver.FILES to read files)"
            val program = kasp { Kasp.parse("a.\n#include \"b.lp\".", includes = resolver(mapOf("b.lp" to "b :- a."))) }
            kasp { Kasp.solve(program).map { it.toString() }.toSet() } shouldBe setOf("a b")
        }

        test("each file is included once, so cycles of includes end") {
            val files = mapOf(
                "a.lp" to "#include \"b.lp\". a :- b.",
                "b.lp" to "#include \"a.lp\". #include \"c.lp\". b :- c.",
                "c.lp" to "#include \"b.lp\". c. #include \"c.lp\".",
            )
            val program = kasp { Kasp.parse("#include \"a.lp\". #include \"c.lp\".", includes = resolver(files)) }
            program.toString() shouldBe "c.\nb :- c.\na :- b."
        }

        test("constants declared in any file apply to every file") {
            val files = mapOf("n.lp" to "#const n = 3.")
            kasp { Kasp.solve(Kasp.parse("p(1..n). #include \"n.lp\".", includes = resolver(files))).map { it.toString() }.toSet() } shouldBe
                setOf("p(1) p(2) p(3)")
        }

        test("an error in an included file names the file") {
            val files = mapOf("bad.lp" to "ok.\nnot ok.")
            either { Kasp.parse("#include \"bad.lp\".", includes = resolver(files)) }.shouldBeLeft().message shouldBe
                "parse error at 2:1: 'not' is not a valid predicate name (in bad.lp)"
            either { Kasp.parse("#include \"none.lp\".", includes = resolver(files)) }.shouldBeLeft().message shouldBe
                "parse error at 1:1: cannot include \"none.lp\": no such program"
            either { Kasp.parse("#include none.") }.shouldBeLeft().message shouldStartWith
                "parse error at 1:10: expected a file name in quotes after #include"
        }

        test("IncludeResolver.FILES reads malformed UTF-8 with replacement characters, as the command line does") {
            val dir = tempdir()
            dir.resolve("bad.lp").writeBytes(byteArrayOf(*"name(\"".toByteArray(), 0xff.toByte(), *"\").".toByteArray()))
            val main = dir.resolve("main.lp").toPath()
            val program = kasp { parseProgram(listOf(ProgramSource("#include \"bad.lp\".", Some(main))), emptyMap(), IncludeResolver.FILES) }
            program.toString() shouldBe "name(\"\uFFFD\")."
        }

        test("IncludeResolver.FILES resolves names against the directory of the including file") {
            val dir = tempdir()
            dir.resolve("sub").mkdir()
            dir.resolve("main.lp").writeText("#include \"sub/rules.lp\". fact(1).")
            dir.resolve("sub/rules.lp").writeText("#include \"more.lp\". #include \"../main.lp\". r(X) :- fact(X).")
            dir.resolve("sub/more.lp").writeText("m(X) :- r(X).")
            val main = dir.resolve("main.lp").toPath()
            val program = kasp { parseProgram(listOf(ProgramSource(main.toFile().readText(), Some(main))), emptyMap(), IncludeResolver.FILES) }
            kasp { Kasp.solve(program).map { it.toString() }.toSet() } shouldBe setOf("fact(1) m(1) r(1)")
            val missing = either { parseProgram(listOf(ProgramSource("#include \"nowhere.lp\".", Some(main))), emptyMap(), IncludeResolver.FILES) }
            missing.shouldBeLeft().message shouldStartWith "parse error at 1:1: cannot include \"nowhere.lp\": NoSuchFileException"
        }
    }

    context("#program and #external") {
        test("#program base. changes nothing; other program parts are an error") {
            parsed("#program base. a. #program base. b.") shouldBe "a.\nb."
            either { Kasp.parse("a.\n#program step(t).\nb(t).") }.shouldBeLeft().message shouldBe
                "parse error at 2:10: only '#program base.' is supported: kasp grounds a single program part"
        }

        test("an external atom is false unless rules derive it, as with clingo's default value") {
            answers("#external p. a :- p. b :- not p.") shouldBe setOf("b")
            answers("#external p(X) : r(X). r(1..2). a(X) :- p(X). q :- not p(1).") shouldBe setOf("q r(1) r(2)")
            answers("#external p. [false] p :- q. {q}.") shouldBe setOf("", "p q")
            answers("#external p. [release] a :- not p.") shouldBe setOf("a")
        }

        test("an external atom declared true or free is true or a choice") {
            answers("#external p(X) : r(X). [true] r(1..2). a :- p(1).") shouldBe setOf("a p(1) p(2) r(1) r(2)")
            answers("#external p. [free]") shouldBe setOf("", "p")
            either { Kasp.parse("#external p. [maybe]") }.shouldBeLeft().message shouldBe
                "parse error at 1:15: expected true, false, free or release but found 'maybe'"
        }

        test("the conditions of an external declaration only select its instances, as in clingo") {
            // clingo 5.8.3: q(1) is true whether or not r holds, and a choice whether or not r holds.
            answers("#external q(1) : r. [true] {r}.") shouldBe setOf("q(1)", "q(1) r")
            answers("#external q(1) : not r. [true] {r}.") shouldBe setOf("q(1)", "q(1) r")
            answers("#external q(1) : r. [free] {r}.") shouldBe setOf("", "q(1)", "r", "q(1) r")
            // A condition that is certainly false selects nothing.
            answers("#external q(1) : r. [true]") shouldBe setOf("")
            answers("#external q(1) : not s. [true] s.") shouldBe setOf("s")
        }

        test("an external atom that a ground rule defines loses its value; other instances keep theirs") {
            answers("#external q(X) : d(X). [true] q(1) :- r. {r}. d(1..2).") shouldBe
                setOf("d(1) d(2) q(2)", "d(1) d(2) q(1) q(2) r")
            answers("#external q(1). [true] q(1) | p.") shouldBe setOf("p", "q(1)")
            answers("#external q(1). [true] { q(1) }.") shouldBe setOf("", "q(1)")
            // A loop through the external atom: once defined, q(1) is unfounded.
            answers("#external q(1). [true] q(1) :- s. s :- q(1).") shouldBe setOf("")
            // Rules the grounder drops (their body is certainly false) define nothing, as with gringo.
            answers("#external q(1). [true] q(1) :- s.") shouldBe setOf("q(1)")
            answers("#external q(1). [true] q(1) :- not s. s.") shouldBe setOf("q(1) s")
        }

        test("clasp's simplifications decide which rules define an external atom") {
            // A tautology, a contradictory body and a satisfied disjunction define nothing; a rule
            // with the atom in its negative body does not define it either.
            answers("#external p. [true] p :- p.") shouldBe setOf("p")
            answers("#external p. [true] p :- not p.") shouldBe setOf("p")
            answers("#external p. [true] p :- q, not q. {q}.") shouldBe setOf("p", "p q")
            answers("#external p. [true] p | q. q.") shouldBe setOf("p q")
            answers("#external p. [true] #external q. [true] p :- not q. q :- not p.") shouldBe setOf("p", "q")
        }

        test("an external atom whose rules are a loop is false, but a tautology does not define it (#34)") {
            // Checked against clingo 5.6.2 and 5.8.3, with and without --eq=0. `a :- a.` alone is dropped:
            answers("#external a. [free] a :- a.") shouldBe setOf("", "a")
            answers("#external a. [free] a :- a, b. {b}.") shouldBe setOf("", "a", "b", "a b")
            answers("#external a. [free] {a; b} :- a.") shouldBe setOf("", "a", "a b")
            answers("#external a. [free] a | b :- a.") shouldBe setOf("", "a")
            // A longer loop, also through an aggregate, defines its atoms:
            for (value in listOf("true", "free", "false")) {
                answers("#external a. [$value] a :- b. b :- a.") shouldBe setOf("")
                answers("#external a. [$value] a :- b. b :- a, c. {c}.") shouldBe setOf("", "c")
                answers("#external a. [$value] a :- a. a :- c. {c}.") shouldBe setOf("", "a c")
                answers("#external a. [$value] a :- 1 <= #count{1 : a}.") shouldBe setOf("")
            }
            // The rule that defines b is part of no loop, and b is as free as a:
            answers("#external a. [free] a :- a. b :- a.") shouldBe setOf("", "a b")
        }

        test("a choice with bounds, or with a condition among several elements, is no tautology (#34)") {
            // As in gringo's output, the body of such a rule is an atom of its own: `x :- a. {a} :- x.`
            for (value in listOf("true", "free", "false")) {
                fun external(rules: String) = answers("#external a. [$value] $rules")
                external("1 {a} :- a.") shouldBe setOf("")
                external("{a; b} 1 :- a.") shouldBe setOf("")
                external("0 {a} :- a.") shouldBe setOf("")
                external("0 {a} :- not a.") shouldBe setOf("")
                external("1 {a} :- not a.") shouldBe emptySet()
                external("{a : c; b} :- a. {c}.") shouldBe setOf("", "c")
                external("{a} 1 :- c, not c. {c}.") shouldBe setOf("", "c")
                external("{a; b} 1 :- c, 1 <= #count{1 : a; 2 : b}. {c}.") shouldBe setOf("", "c")
            }
            // One element without bounds is `{a} :- a, c.`, and a body that is never true defines nothing:
            answers("#external a. [free] {a : c} :- a. {c}.") shouldBe setOf("", "a", "c", "a c")
            answers("#external a. [free] {a; b} 1 :- c.") shouldBe setOf("", "a")
            // Its own condition stays in the element's rule, which is a tautology here:
            answers("#external a. [free] {a : a; b}. {c}.") shouldBe setOf("", "a", "b", "c", "a b", "a c", "b c", "a b c")
        }

        test("the variables of a choice over external atoms are kept (#34)") {
            fun external(rule: String) = answers("#external p(X) : d(X). [free] d(1..2). $rule #show p/1.")
            external("{p(X)} 1 :- p(X), d(X).") shouldBe setOf("")
            external("{p(1..2); p(3)} :- p(1).") shouldBe setOf("")
            external("{p(X); p(X+1)} N :- p(X), d(X), N = 5.") shouldBe setOf("")
            external("{p(1..2)} :- p(1).") shouldBe setOf("", "p(1)", "p(1) p(2)")
            external("N {p(Y) : d(Y)} N :- d(X), N = X, X < 2, #count{Y : p(Y)} >= 0.") shouldBe setOf("p(1)", "p(2)")
        }

        test("messages have the choice rule as written (#34)") {
            fun message(rules: String) = either { Kasp.solve("#external p(X) : d(X). [free] d(1..2). $rules") }.shouldBeLeft().message
            message("{p(X) : d(X); q} :- not p(X).") shouldBe "unsafe variable(s) X in rule: {p(X):d(X);q} :- not p(X)."
            message("1 {p(1)} :- #sum{-1 : p(1); 1 : p(2)} >= 0.") shouldBe
                "grounding error: recursive #sum with a negative weight is not supported (it is not monotone): " +
                "{p(1)} :- #sum{-1:p(1);1:p(2)}>=0."
        }

        test("an external atom is in the domain whatever its value, so rules over it define atoms") {
            answers("#external r(2). #external q(2). [true] q(2) :- r(2).") shouldBe setOf("")
        }

        test("the first declaration of an atom gives its value, unless one releases it") {
            answers("#external p. [free] #external p. [true]") shouldBe setOf("", "p")
            answers("#external p. [true] #external p. [release]") shouldBe setOf("")
        }

        test("an external declaration prints as one") {
            parsed("#external q(X) : d(X), not e(X). [true]") shouldBe "#external q(X) : d(X), not e(X). [true]"
            parsed("#external q. [free]") shouldBe "#external q. [free]"
            parsed("#external q.") shouldBe "#external q. [false]"
        }

        test("a navigation atom may follow an external declaration") {
            parsed("#external p. [e.skills](E, S) :- q(E, S).") shouldBe "#external p. [false]\n[e.skills](E,S) :- q(E,S)."
        }
    }

    context("recursive aggregates") {
        test("company controls: X controls Y if the shares it owns, directly or through controlled companies, exceed 50%") {
            answers(
                """
                company(a;b;c;d).
                owns(a,b,60). owns(a,c,20). owns(b,c,40). owns(c,d,51). owns(b,d,10). owns(d,a,5).
                controls(X,Y) :- company(X), company(Y), X != Y,
                    #sum{ S,Z : owns(Z,Y,S), controls(X,Z) ; S,X : owns(X,Y,S) } > 50.
                #show controls/2.
                """,
            ).map { it.split(" ").filter { a -> a.startsWith("controls") }.joinToString(" ") }.toSet() shouldBe
                setOf("controls(a,b) controls(a,c) controls(a,d) controls(c,d)")
        }

        test("threshold activation: a node is active when at least two of its neighbours are") {
            val program = """
                edge(1,2). edge(2,3). edge(3,4). edge(4,1). edge(1,3). edge(2,4). edge(4,5). edge(5,6). edge(6,4).
                edge(X,Y) :- edge(Y,X).
                active(1). active(2).
                active(Y) :- edge(_,Y), #count{ X : edge(X,Y), active(X) } >= 2.
                #show active/1.
            """
            answers(program).single() shouldBe "active(1) active(2) active(3) active(4)"
        }

        test("an atom cannot support itself through an aggregate") {
            answers("p(1) :- #count{X : p(X)} >= 1.") shouldBe setOf("")
            answers("m :- #max{ 3 : m; 1 : n } >= 2. n.") shouldBe setOf("n")
            answers("k :- #min{ 1 : k; 5 : l } <= 2. l.") shouldBe setOf("l")
            answers("q :- #sum{ 1 : q; 1 : r } >= 1, not s. s :- not r. r :- not s.") shouldBe setOf("s", "q r")
        }

        test("mutual recursion through a #count with a lower bound") {
            answers("p(1) :- a. p(2) :- a. p(3). a :- 2 <= #count{ X : p(X) }. b :- not c. c :- not b. p(4) :- b.") shouldBe
                setOf("a b p(1) p(2) p(3) p(4)", "c p(3)")
        }

        test("an upper bound only needs to hold in the answer set; = needs both") {
            // y(4) counts itself: with one x chosen the count would be 2.
            answers("{ x(1..3) }. y(X) :- x(X). y(4) :- #count{ X : y(X) } <= 1.") shouldBe setOf(
                "y(4)", "x(2) x(3) y(2) y(3)", "x(1) x(3) y(1) y(3)", "x(1) x(2) y(1) y(2)", "x(1) x(2) x(3) y(1) y(2) y(3)",
            )
            answers("p(1). p(X) :- #count{Y : p(Y)} = X.") shouldBe setOf("p(1)")
            answers("p(X) :- #count{Y : p(Y)} = X, X < 3.") shouldBe emptySet()
        }

        test("recursive aggregates under negation and in choice rules") {
            answers("a :- not #count{ 1 : a } >= 1.") shouldBe emptySet()
            answers("{ a(1..3) } :- #count{ X : a(X) } < 2.") shouldBe setOf("", "a(1)", "a(2)", "a(3)")
        }

        test("a recursive aggregate compared with != at an end of its range is convex, as clingo agrees") {
            // r(1) is certain, so the count starts at 1: != 1 means > 1, which r(2) cannot support alone.
            answers("p(1). p(2) :- #count{Y : p(Y)} != 1.") shouldBe setOf("p(1)")
            answers("{ q }. p :- #count{ 1 : q; 2 : p } != 0.") shouldBe setOf("", "p q")
            answers("{ q }. p :- #count{ 1 : q; 2 : p } != 2.") shouldBe setOf("p")
            answers("{q}. p :- #max{ 1 : q; 3 : p } != 2.") shouldBe setOf("p", "p q")
            answers("{q}. p :- #min{ 1 : q; 3 : p } != 1.") shouldBe setOf("p", "q")
            // No subset of the weights sums to 2: the comparison always holds.
            answers("{q}. p :- #sum{ 1 : q; 3 : p } != 2.") shouldBe setOf("p", "p q")
        }

        test("an aggregate in a recursive component that is not recursive in its ground rules is an ordinary one") {
            answers("d(1..4). e(1). e(2). e(4). reach(1). reach(Y) :- d(Y), #count{X : reach(X), e(X), X < Y} != 0.") shouldBe
                setOf("d(1) d(2) d(3) d(4) e(1) e(2) e(4) reach(1) reach(2) reach(3) reach(4)")
            answers("{ q(1..3) }. p(Y) :- q(Y), #sum{ -X,X : p(X), X < Y } > -2.") shouldBe setOf(
                "", "p(1) q(1)", "p(1) p(2) q(1) q(2)", "p(1) p(2) q(1) q(2) q(3)", "p(1) p(3) q(1) q(3)", "p(2) q(2)",
                "p(2) q(2) q(3)", "p(3) q(3)",
            )
            answers("{ q(1..3) }. p(Y) :- q(Y), #sum{ -X,X : p(X), X < Y ; 1 : q(1) } != 0.") shouldBe setOf(
                "", "p(1) q(1)", "p(1) q(1) q(2)", "p(1) q(1) q(2) q(3)", "p(1) q(1) q(3)", "q(2)", "q(2) q(3)", "q(3)",
            )
        }

        test("recursion through a non-convex aggregate is an error") {
            either { Kasp.solve("p(1). { q }. p(2) :- #count{Y : p(Y); 3 : q} != 2.") }.shouldBeLeft().message shouldBe
                "grounding error: recursive aggregate with '!=' is not supported (it is not convex): p(2) :- #count{Y:p(Y);3:q}!=2."
            either { Kasp.solve("{q}. p :- #min{ 1 : q; 3 : p } != 3.") }.shouldBeLeft().message shouldStartWith
                "grounding error: recursive aggregate with '!=' is not supported (it is not convex)"
            either { Kasp.solve("{ q }. p :- #sum{ -1 : q; 2 : p } >= 0.") }.shouldBeLeft().message shouldStartWith
                "grounding error: recursive #sum with a negative weight is not supported"
        }
    }
})
