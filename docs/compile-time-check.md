# Compile-time check of ASP text

Spike and design for issue #18: check the ASP text of modules while the Kotlin code is compiled, against
the classes it is mapped to, so that syntax errors, unsafe rules, wrong arities and wrong column names
fail the build instead of the first `solve()`. Jdlvc could do this for JASP because JASP's ASP blocks are part
of the language it compiled (whitepaper, section on JASP); kasp's are Kotlin strings put together at run time,
and most of this document is about what that allows. Stage 1 is implemented in `kasp-check`;
[Stage 1 as built](#stage-1-as-built) says where it differs from the design. The findings come from
throwaway prototypes outside the repository (see [Prototypes](#prototypes)), built with Maven 3.9.15,
Kotlin 2.5.0 and JDK 25 on 2026-12-21.

In short:

- **KSP cannot do it.** Its API has no function bodies, so it never sees `+"""..."""`; the only ASP text a
  processor could read was an annotation argument. It runs under Maven only through a community plug-in, and
  KSP 2.3.15 analyses with its own Kotlin front end (2.4.20-dev), which rejected kasp's context parameters.
- **A K2 compiler plug-in can.** A prototype FIR checker, added to `kotlin-maven-plugin` as a dependency, saw
  the literals, the folded constants, the template holes with their types and the reified type arguments of
  `input()`. It ran kasp's parser, schema rewriter and safety check inside the compiler and failed the Maven
  build with errors at the right line and column *inside* the string.
- **The price is coupling to the Kotlin compiler.** The same plug-in jar crashed the compilation under
  Kotlin 2.4.21 and could not be loaded by 2.3.21. It must be built for the Kotlin version it runs in, and
  fixed for most Kotlin releases. The IDE will not run it while typing.
- **What can be checked without false errors is smaller than the issue lists.** A module's program is put
  together at run time, so the checker reports only what kasp would certainly reject, whatever the other
  fragments, branches and templates add. That covers syntax and safety of each statement whose text is
  constant, arities against declarations the module always makes, and column names and navigation paths in
  modules whose every use is visible. Undefined predicates are not errors in ASP, and are not reported.
- **Recommendation:** a new module `kasp-check`, a K2 checker plug-in built for the Kotlin version of the
  kasp release it belongs to, in three stages: statement checks (about 550 lines and 500 lines of tests),
  module checks against mapped classes (about 700 and 600), navigation and sessions (about 500 and 400).
  Before them the core gets a few internal entry points (about 120 lines) and no compiler dependency.

## What a check can find

The errors kasp raises today, and whether the text alone decides them:

| Error at run time | Decided by | At compile time |
|---|---|---|
| `ParseError` | one statement | yes |
| `UnsafeRule` | one statement | yes (constants do not matter, see below) |
| `GroundingError` for an aggregate without a comparison, a nested aggregate | one statement | yes |
| `GroundingError` for recursion through a non-convex aggregate | the whole program | only if the cycle lies in one fragment (stage 3 at the earliest) |
| `MappingError` "navigation atoms cannot occur in rule heads" | one statement | yes |
| `ArityMismatch` of a mapped or declared predicate | statement and the module's declarations | yes, if the declaration is certain |
| `UnknownColumn`, `UnknownSchema`, missing head column | statement and *all* declarations of the predicate | only if the module is closed (see below) |
| `MappingError` of a class (collection without `@AspAssociation`, no primary constructor, ...) | the class | yes, for the default `Mapper` |
| `ConversionError`, `DatabaseError`, errors that depend on the data | data | no |

A predicate that no rule and no input defines is not an error: it is false, and kasp says nothing about it.

## How a module's program comes about

`AspModule` keeps the text of every `rules(s)`, `m += s` and `+s` as a fragment and parses
`fragments.joinToString("\n")` when the module is solved. The fragments come from loops, branches, helper
functions and string templates, and from later `session.add` calls. Figure 6 of the JASP paper, as
`ModuleSpec` has it, does all of these:

```kotlin
val max = listOf("dayHours" to 12, "weekHours" to 36, "weekOvertime" to 10)
for ((column, limit) in max) {
    teambuilding += """
        exceedTimeLimit(E,Sh) :- shift(id: Sh, date: D, duration: Dur),
            calendar(date: D, employee: E, $column: M), Dur + M > $limit.
    """
}
```

Run against the 0.7.0-SNAPSHOT jar, these programs show what a checker must not assume:

| Program | At run time |
|---|---|
| `+"q(1). r(1). p(X) :- q(X),"` then `+"r(X)."` | `[[p(1)]]`: one rule across two fragments |
| `"r(X)."` on its own | `unsafe variable(s) X in rule: r(X).` |
| `val cond = "q(X)"` and `+"q(1). p(X) :- $cond."` | `[[p(1)]]`: the template binds `X` |
| `val extra = "q(2). % "` and `+"q(1). ${extra}p(X) :- r(X).\ns :- q(2)."` | `q(1), q(2), s`: the template adds a statement and comments out `p(X) :- r(X).` |
| `p :- not colr(a). q :- col(a).` | `[[p]]`, no error or warning |
| `q(2). p(X) :- q(X+n).` with `n` undefined, `#const n = 1.` in another fragment, `constant("n", 1)` or `constant("n", "a")` | accepted every time |

So a fragment that is checked on its own can be the end of a statement that began in another, a template
can supply the literal that binds a variable, and after a `String` template nothing in the rest of the
fragment is certain. The last row matters too: `#const` values and `constant(...)` are ground terms, and
safety only asks whether a term is ground, so a statement's safety does not depend on constants defined
elsewhere.

## Findings

### KSP

A processor (`ksp-probe`) walked every symbol of a file with a module built in a function body:

```kotlin
const val COLORING = "col(X,red) | col(X,green) | col(X,blue) :- node(X)."

@AspText(COLORING + " :- col(X,C), col(Y,C), arc(X,Y).")
fun coloring(arcs: Set<Arc>, nodes: Set<String>, strict: Boolean) = kasp {
    aspModule {
        input("arc", arcs)
        input("node", nodes)
        +"""
            col(X,red) | col(X,green) | col(X,blue) :- node(X).
            :- col(X,C), col(Y,C), arc(X,Y).
        """
        if (strict) +":- col(X,red), arc(X,Y)."
    }.first(relation<Colored>("col"))
}
```

- **Maven.** Google publishes no Maven plug-in for KSP. `me.kpavlov.ksp.maven:ksp-maven-plugin:0.5.0` (built
  for Kotlin 2.5.0, updated 2026-12-07) ran the processor with `symbol-processing-aa-embeddable:2.3.15`.
  `io.mcarle:ksp-maven-plugin` (2.3.5-1) also exists; `com.dyescape:kotlin-maven-symbol-processing` stopped
  at 1.6 in 2023, before KSP2.
- **No bodies.** `KSFunctionDeclaration` offers `getParameters`, `getReturnType`, `getAnnotations`,
  `getDocString`, `getDeclarations`, ... and nothing for the body; `KSPropertyDeclaration` has no
  initializer. Of all strings reachable through the API, one contained ASP text: the `@AspText` argument,
  evaluated to the concatenated constant. A `const val` is visible as `const=true`, but not its value.
- **Positions** are declarations: `Demo.kt:12: ...`, a line and no column.
- **Its own compiler.** The jar records `META-INF/ksp.compiler.version` = `2.4.20-dev-6138`. Analysing the
  Kotlin 2.5.0 sources it reported `Demo.kt:25: To call contextual declarations, specify the
  '-Xcontext-parameters' compiler option.` for the `.first(...)` call, which takes its `Raise` as a context
  parameter, and failed the build.
- **Through its internals** the body is reachable: by reflection,
  `KSFunctionDeclarationAAImpl.getKtDeclarationSymbol().getPsi().getText()` returned the 474 characters of
  `coloring`. Resolving the calls in it would mean using the shaded Analysis API inside KSP
  (`ksp.org.jetbrains.kotlin...`), which is neither API nor stable.

KSP fits only if the ASP text moved into annotations, which would change how kasp is used and still not see
templates or loops. It is ruled out.

### K2 compiler plug-in

The prototype (`kasp-fir-probe`, 350 lines) is a `CompilerPluginRegistrar` that registers a
`FirAdditionalCheckersExtension` with one `FirFunctionCallChecker`. The checker reacts to calls of
`AspModule.rules`, `plusAssign`, `unaryPlus`, `input`, `output`, `schema` and `aspModule`.

**Maven.** Listing the plug-in jar and kasp as dependencies of `kotlin-maven-plugin` was enough, with no
`<compilerPlugins>` entry and no option; Arrow came along as kasp's dependency. A published kasp-check would
depend on kasp, so one entry does:

```xml
<plugin>
  <groupId>org.jetbrains.kotlin</groupId>
  <artifactId>kotlin-maven-plugin</artifactId>
  <version>${kotlin.version}</version>
  <dependencies>
    <dependency><groupId>io.kasp</groupId><artifactId>kasp-check</artifactId><version>${kasp.version}</version></dependency>
  </dependencies>
</plugin>
```

`kotlin-maven-plugin` 2.5.0 compiles in the Kotlin daemon by default (`useDaemon`, property
`kotlin.compiler.daemon`). The checker worked in the daemon and in process (`-Dkotlin.compiler.daemon=false`).
Since the compiler may run in another JVM, options must be compiler plug-in options, not system properties.

**Errors.** The demo (16 fragments, 5 declarations) failed the build with:

```
[ERROR] Demo.kt:26:22 ASP syntax: parse error at 4:22: expected ')' but found ':-'
[ERROR] Demo.kt:29:37 ASP mapping: predicate 'person' has no column 'agee' (columns: name, age, address.city, address.zip)
[ERROR] Demo.kt:31:11 ASP: unsafe variable(s) X in rule: bad(X) :- not node(X).
[ERROR] Demo.kt:32:11 ASP: unsafe variable(s) Y in rule: say("a\"b") :- node(X), Y>1.
[ERROR] Demo.kt:39:25 ASP mapping: predicate 'arc' is mapped with arity 2 but used with arity 1 in: p(X) :- q(X), arc(X).
[ERROR] Demo.kt:46:4 ASP syntax: parse error at 3:5: expected ')' but found end of input
```

Each position is the token or statement in the Kotlin source: line 26 column 22 is the `:-` in the third
line of a `"""...""".trimIndent()` block, 29:37 the `agee:` of `old(N) :- person(name: N, agee: A), A > 70.`,
32:11 the start of a statement written with escapes (`"say(\"a\\\"b\") :- ..."`). The errors are reported on
a `KtOffsetsOnlySourceElement(start, end)` built from offsets of the literal. `@Suppress("KASP_ASP_ERROR")` on
the enclosing function removed its error, so the usual Kotlin suppression works for plug-in diagnostics.

**What it sees.** The checker logged what FIR offers for each argument:

| Kotlin | FIR | Evaluated by the compiler | What the checker gets |
|---|---|---|---|
| `+"tall(N) :- human(name: N, height: H), H > 190."` | `FirLiteralExpression` | the string | the text and its offsets |
| `+COLORS` (`const val`) | `FirPropertyAccessExpression` | the string | the text, at the use site |
| `+"""...""".trimIndent()` | call of `trimIndent` | the trimmed string | the receiver literal (see below) |
| `+("a :- b. " + "b :- c(X).")` | `FirStringConcatenationCall` | the string | two literals with their offsets |
| `rules("big(X) :- node(X), X > $LIMIT.")` | concatenation | the string | literals and the constant `3` |
| `rules("limit(${limit}).")` | concatenation | `NotConst` | literal, hole of type `kotlin/Int`, literal |
| `+"used($c) :- col(_,$c)."` in a `for` | concatenation | `NotConstValInConstExpression` | holes of type `kotlin/String` |
| `+"human($column: X) :- node(X)."` | concatenation | `NotConst` | hole of type `kotlin/String` in a column position |
| `input("arc", arcs)` with `arcs: Set<Arc>` | call with inferred type arguments | | type argument `demo/Arc` |
| `input<Person>("person", people)` | call | | `demo/Person`; columns from the class symbol: `name, age, address.city, address.zip` |
| `schema("edge", "from", "to")` | call with a vararg | | the constant names |

Every piece of a template has its own source offsets, so a position inside a template is exact as well.
`trimIndent()` and `trimMargin()` need no position mapping if the checker parses the untrimmed literal:
`trimIndent` changes only whitespace at the start of lines, which ASP ignores (it does change the content of
a quoted ASP string that spans lines, which no check looks at). `trimMargin` removes the `|` margin, so it
must be applied, with its own offset map.

**kasp inside the compiler.** The plug-in classloader held kasp and Arrow. `parseProgram`, the public
`AspModule.schema(...)` plus `program()` (schema rewriting and arity validation) and `Kasp.ground(...)` (for
`UnsafeRule`) ran there unchanged. kasp's `Mapper` cannot: it reads classes with kotlin-reflect, and the
classes being compiled have no class files yet, nor is the user's class path the plug-in's. The prototype
computed columns from FIR class symbols instead (primary constructor parameters, basic types, enums,
embedded classes), and they matched what the `Mapper` computes for those classes. Doing this for all of
`Mapper` means a second implementation of its rules; see [Mapping](#mapping-without-reflection).

Feeding `schema(...)` to a module is not enough for entities: it cannot say which columns are generated, so
`assign(employee: Em, shift: Sh, skill: Sk)` in Figure 6 would be rejected with "column 'id' must be given
in the head atom" (`SchemaRewriter.named`). The checker needs an internal entry point that takes schemas with
generated columns and, for navigation, the association model.

**Kotlin versions.** The jar built against 2.5.0, used unchanged:

| Compiler | Result |
|---|---|
| 2.5.0 | works (daemon and in process) |
| 2.4.21 | the whole compilation fails: `FileAnalysisException ... NoSuchMethodError: 'java.lang.CharSequence org.jetbrains.kotlin.KtSourceElement.getText()'` |
| 2.3.21 | the plug-in cannot be loaded: `NoClassDefFoundError: org/jetbrains/kotlin/extensions/ExtensionPointDescriptor` |

Compiling the prototype also showed how loose the API is. `FirExpressionEvaluator.evaluateExpression` needs
the opt-in `PrivateConstantEvaluatorAPI` ("Internal FirExpressionEvaluator API. Should be avoided because it
can be changed or dropped anytime"), direct access to class members needs `DirectDeclarationsAccess`, and the
`KtDiagnosticFactoryToRendererMap` constructor is internal. Under 2.4.21 a method the checker calls does not
exist, under 2.3.21 a class of the registration API does not. A plug-in built for one Kotlin version is for
that version.

**IDE.** Not tested: there is no IDE on this machine. From JetBrains' K2 mode and community reports, the IDE
applies only the compiler plug-ins it bundles unless the registry key
`kotlin.k2.only.bundled.compiler.plugins.enabled` is switched off
([Kotlin Slack](https://slack-chats.kotlinlang.org/t/29840794/i-have-a-question-about-compiler-plugins-i-understood-at-kot),
[another thread](https://slack-chats.kotlinlang.org/t/32851518/how-do-you-disable-the-kotlin-k2-only-bundled-compiler-plugi)),
and then it runs the plug-in on its own Kotlin version, which the table above says breaks. Whether the IDE's
Maven import passes a plug-in given as a `kotlin-maven-plugin` dependency at all is unknown. Expect the errors
in the Maven build, including a build that the IDE delegates to Maven, and no highlighting while typing.

### Lighter alternatives

**A check from a test.** With today's public API a test can build a module with empty inputs and check it
without data:

```kotlin
fun check(m: AspModule): String = either { Kasp.ground(m.program()); "ok" }.fold({ it.message }, { it })
```

On the demo module it gave `parse error at 4:10: expected ')' but found ':-'`, and on a small module with an
arity error and an unsafe rule only the arity error. It never cries wolf, because it checks the program that
really is assembled (for the arguments the test passes), and it uses the real `Mapper`. But positions are
lines of the joined program, not of the Kotlin source; it stops at the first error; and every module needs
a test that builds it, including each branch. A project whose tests run its modules already gets these
errors from those tests.

**A Maven goal on the built classes.** After compilation the classes can be loaded, so kasp's own `Mapper`
would do the mapping. The bytecode of the demo has:

- the constant fragments as `ldc`, already trimmed (`col(X,C) :- node(X), color(C), not other(X,C).\n...`),
  with `const val` and `+` folded (`big(X) :- node(X), X > 3.`);
- templates as `invokedynamic makeConcatWithConstants` with recipes such as `used(\u0001) :- col(_,\u0001).`
  and the hole types in the descriptor (`(Ljava/lang/String;Ljava/lang/String;)`);
- `input("arc", arcs)` inlined to `ldc Iterable.class`, `ldc demo/Arc.class`, `Reflection.typeOf`,
  `AspModule.addInput`;
- the `aspModule { }` body as a separate method `cases$lambda$0(..., AspModule)`;
- line numbers, no columns.

A goal would have to follow the module through locals and lambdas with an ASM data-flow analysis, recognise
Kotlin's code shapes (which change with `-Xstring-concat`, inlining and the JVM target), and map lines back to
columns by reading the source; folded `trimIndent` strings no longer match the source text. It is independent
of the compiler version and avoids a second mapping implementation, but it is the larger and more brittle
program, and its errors come after compilation, in the Maven log.

**Not prototyped.** The Kotlin Analysis API in standalone mode (what KSP2 and Dokka are built on) could
resolve the source in a Maven goal with its own compiler, decoupled from the user's; it is not on Maven
Central (no `org.jetbrains.kotlin:analysis-api-*` there), carries no compatibility promise and weighs as
much as a compiler. An IR plug-in sees the same as the FIR checker but has no path to the IDE and no better
compatibility, so FIR is the better place.

## Options compared

| | KSP | FIR checker plug-in | Test-time check | Maven goal on classes |
|---|---|---|---|---|
| Sees fragments in function bodies | no | yes | the assembled program | yes, from bytecode |
| Template holes and their types | no | yes | evaluated | recipe and JVM descriptor |
| Reified types of `input` | no | yes | yes (real `KType`) | yes (`Reflection.typeOf`) |
| Mapping | n/a | second implementation over symbols | kasp's `Mapper` | kasp's `Mapper` |
| Error positions | declaration line | line and column in the string | none in the source | line |
| Runs under Maven | community plug-in | `kotlin-maven-plugin` dependency | surefire | own goal |
| Kotlin version coupling | KSP's own front end lags | per Kotlin release | none | Kotlin code shapes |
| IDE while typing | no | not by default | no | no |
| False errors | n/a | none, by the rules below | none | none, by the same rules |
| Size, main code (estimate) | n/a | about 1,900 lines (stages 0 to 3) | about 100 lines | about 2,000 lines (guess) |

## Recommendation

Build a **K2 FIR checker plug-in in a new module `kasp-check`**, for the Kotlin version of the kasp release it
belongs to, in the stages below. It is the only option that gives build errors at the place in the source,
which is what the issue asks for, and it works with Maven by adding one dependency. Its weak points, the
second mapping implementation and the coupling to the compiler, are contained: the mapping is compared with
the real `Mapper` by a test, and the compiler-facing code stays a thin layer around a checking core that
knows nothing of the compiler.

Do not build the bytecode goal. If a check for other Kotlin versions is wanted later, the same checking core
can serve a small test-time API (stage 4).

## What is checked, and what is not

The rule: **report only what kasp would certainly reject at run time, whatever else the program contains.**
When in doubt the checker stays silent.

### The text model

For each text argument the checker builds a list of pieces: constant text with the source offset of every
character (literals, `const val`, `+` of constants, templates of constants, `trimIndent`, `trimMargin`), and
holes for anything else, with the hole's static type. A hole is

- *numeric* if its type is `Int`, `Long`, `Short` or `Byte` (the text is an optional `-` and digits) or
  `Boolean`;
- *opaque* otherwise: `String`, `Char`, `Double` (contains a `.`), enums (whose `toString` can be overridden),
  any other object. The demo above shows an opaque hole adding a statement and a `%` comment.

A fragment is split into statements with kasp's lexer. A statement is **checkable** if it contains no hole and
no opaque hole comes before it in the fragment; numeric holes make their own statement uncheckable but leave
the statement boundaries intact. A text argument that is not a string expression the checker knows (a
variable, a function result, `joinToString`) is one opaque hole.

### Fragments are whole statements

kasp joins fragments with a line break, and a statement can be split over two fragments (verified above), in
which case the second fragment checked alone could look unsafe. The checker therefore assumes **every
fragment holds whole statements**. The design makes this a documented contract of `rules`, `+=` and `+`
(KDoc only, no change in behaviour) and enforces what it can see:

- a constant fragment that ends inside a statement (its last token is not `.`, or a block comment or string is
  left open) gets a *warning*, and its last statement is not checked;
- in a module scope (below) with such a fragment, the first statement of every other fragment is not checked.

What remains is a statement split between two functions, of which the checker sees only one. Whether that is
acceptable is [open decision 2](#open-decisions); the alternative is to never check the first statement of a
fragment, which leaves most one-line fragments unchecked.

### Stage 1: statement checks

For every checkable statement of `AspModule.rules`, `+=`, `+`, `AspSession.add(String)`, `Kasp.parse`,
`Kasp.solve`, `Kasp.ground` and `Kasp.session` (text), and the assumption strings of `AspSession.solve`,
`isSatisfiable`, `first` and `assign` (syntax only):

- syntax errors, at kasp's token;
- unsafe variables (independent of constants, see above), at the statement;
- the per-statement grounding errors: an aggregate without a comparison, a nested aggregate;
- a navigation atom in a head;
- `#include` in module text, which modules reject.

Named and navigation atoms are treated as ordinary atoms for safety: the variables they bind and use do not
depend on the schema.

### Stages 2 and 3: checks against the mapped classes

These need the declarations of the module, which can be made anywhere the module object goes. The checker
works on **module scopes**: the body of an `aspModule { }` lambda, plus, if its result is stored in a local
`val`, the later uses of that `val` in the same function. A scope is **closed** if the module is used only as
receiver of `AspModule`'s members and of the known source functions (`fromTable`, `fromQuery`, `fromSparql`,
`fromGraph`), and is never passed on, stored, returned, captured by another lambda or turned into a session.
A declaration is **certain** if it is at the top level of the scope (not inside `if`, `when`, a loop, `try` or
a lambda) and its predicate name is constant. The module's `Mapper` must be the default one; with any other,
a class may be a basic type through a custom codec, so no mapping check runs.

| Check | Reported when |
|---|---|
| Arity of a positional atom of a mapped or `schema`-declared predicate | a certain declaration in the scope gives the arity, open or closed scope (another declaration with another arity would itself be an error) |
| Unknown column in named notation | closed scope and every declaration of the predicate is certain (the first registration's columns win, as in `collectSchemas`) |
| Named notation or navigation on a predicate without schema | closed scope, no source with a non-constant predicate |
| Missing non-generated column in a head | as for unknown columns, with the entity's key columns as generated |
| Navigation path errors (unknown root, step, non-entity root, past a basic value) | closed scope, every class on the path mapped (as built: see stage 3) |
| Mapping errors of a class used by `input` or `output` | the error is certain for the class (no primary constructor, collection without association annotation, recursive embedding, ...); as built also in branches and open scopes |

A fragment in a branch or loop is still checked against the certain declarations: whenever it is added, they
are there too. A source whose columns are read from a database at run time (`fromTable`) makes its
predicate's schema unknown: present, columns unknown.

### Not reported

- **Undefined predicates.** `p :- not colr(a).` is a valid program; inputs, sources, `facts(...)`, sessions
  and `#external` all define predicates the text does not. A "did you mean `col`?" warning would be possible
  only in closed scopes without sources, opaque fragments or sessions, and would still flag predicates that
  are false on purpose. Not planned; [open decision 4](#open-decisions).
- Statements with templates, the rest of a fragment after an opaque template, text that is not a known
  string expression, text added in other functions or files.
- Anything that depends on data: conversions back to objects, database errors, arithmetic on values.
- Properties of the whole program, such as recursion through a non-convex aggregate, except possibly a cycle
  within one fragment (stage 3, if it is worth it: adding rules can only add such recursion).
- Modules with a custom `Mapper` (mapping checks only).

### Severity and suppression

Findings are errors with names per kind (`KASP_SYNTAX`, `KASP_UNSAFE_RULE`, `KASP_ARITY`, `KASP_COLUMN`,
`KASP_SCHEMA`, `KASP_NAVIGATION`, `KASP_MAPPING`), so `@Suppress("KASP_UNSAFE_RULE")` silences one kind where
needed. The open-fragment finding and an unsupported compiler version are warnings. A plug-in option can
turn all errors into warnings.

## Mapping without reflection

The checker needs, for a type used by `input`, `output` or a navigation path, what `Mapper` computes: the
predicate name (`@AspPredicate`, `@Table`, `@Entity`, or the decapitalised simple name), the columns with
their names (`@AspColumn`, `@Column`, `address.city` for embedded classes, `employee` or `employee.k` for
references), the key columns of entities (`@AspId`, `@Id`, `@EmbeddedId`), transient parameters, and the
associations with their predicates and element shapes. From FIR this is the primary constructor's parameters,
the matching properties, their types and annotations by class id.

The result is three-valued: **known**, **failed** (when kasp would certainly raise a `MappingError` for the
class), or **unknown**, which turns off every check that needs it. Unknown covers what the checker does not
model exactly: Java classes, generic parameters, value classes, a parameter that matches an inherited
property, annotations whose retention kotlin-reflect would not see.

Two ways to keep it equal to `Mapper`:

1. **A second implementation plus a differential test** (recommended for now). kasp-check's tests compile a
   corpus of mapped classes (those of `ModuleSpec`, `JdbcSpec` and more) with the plug-in writing out its
   mappings, load the compiled classes, and compare with `Mapper`'s columns, keys, predicates and associations.
   About 250 lines plus 150 of test. The core stays as it is.
2. **One implementation over an abstract class model**: refactor `Mapper.buildMapping` to read a small
   interface (constructor parameters, types, annotations), implemented once with kotlin-reflect and once over
   FIR symbols. No drift, but it rewrites a well-tested part of the core, and its reflection side must keep
   behaving exactly as now.

## Module layout

```
kasp/          core, unchanged behaviour; new @KaspInternalApi entry points, no compiler dependency
kasp-check/    the plug-in: io.kasp.check (checking core) and io.kasp.check.fir (compiler layer)
kasp-rdf/
```

- **kasp** gets, marked `@KaspInternalApi`:
  - parsing with spans: statement and atom offsets and the offset of a parse error, kept beside the AST
    (`Atom` and the statements are public data classes, so no new fields);
  - a check of statements without grounding: what `Grounder.compileAll` checks (safety, the per-statement
    grounding errors), callable on a list of statements;
  - for stage 2, a schema rewriting entry that takes reflection-free schemas: columns, generated columns and,
    for stage 3, the navigation model that `SchemaRewriter.defineNavigation` reads from `ClassMapping` today.
- **kasp-check** depends on kasp and, in `provided` scope, on `kotlin-compiler-embeddable` of
  `${kotlin.version}`. The package `io.kasp.check` holds the text and module model and the checks; it does not
  import compiler classes and is unit-tested with kotest. `io.kasp.check.fir` holds the registrar with its
  version guard, the command-line processor for options, the FIR checkers, the extraction of text, scopes and
  mappings from FIR, and the diagnostic factories. Its tests compile Kotlin snippets in process with the
  plug-in and compare the diagnostics, positions included.
- kasp's own build does not use the plug-in. One test module in the build (or the kasp-check tests) compiles
  the examples from the README with it, so that a false error in documented usage fails kasp's build.
- Users add the dependency to `kotlin-maven-plugin` as shown above. With Gradle the same jar would go on the
  compiler plug-in class path (not tried); nothing in the design depends on Maven.

## Stages

| Stage | Content | Main | Tests |
|---|---|---|---|
| 0 | core entry points: spans, statement check without grounding; KDoc for the fragment contract | 120 | 150 |
| 1 | plug-in skeleton, version guard, options, diagnostics; text model; statement checks for all text entry points | 550 | 500 |
| 2 | module scopes, closedness and certainty; FIR mapping of basic, enum, embedded, reference and entity types; arity, columns, schemas, head columns; differential mapping test; core schema entry | 700 | 600 |
| 3 | associations and navigation; mapping errors at `input`/`output`; `session.add { }` increments; known source functions (left out, see "Stage 3 as built") | 500 | 400 |
| 4 (optional) | test-time `checkModule(module)` on the same checking core, collecting all findings; README section | 150 | 150 |

Lines are estimates from the prototype, which does part of stages 1 and 2 in 350 lines. As built, stage 2
took about 1,350 lines of main code and 1,500 of tests, stage 3 about 400 and 1,100. Each stage is
mergeable alone; stage 1 is useful without any mapping.

## Maintenance per Kotlin release

After 2.3.21, Maven Central lists 2.4.0, 2.4.10, 2.4.20, 2.4.21 and 2.5.0: a language release twice a year
and tooling and bug-fix releases between them. The FIR checker API is not stable across them, as the
prototype's failures under 2.4.21 and 2.3.21 show. For every Kotlin version kasp moves to:

- build kasp-check against it and run its compiler tests: part of the release;
- fix what moved: expected for most minor releases, typically a few renamed or re-signed functions
  (half a day to two days; more if FIR changes how a call or a template is represented);
- avoid the riskiest APIs from the start: fold constants with kasp-check's own code and
  `evaluatePropertyInitializer` for `const val` instead of the private `FirExpressionEvaluator.evaluateExpression`,
  and keep the FIR layer to about 350 lines.

The plug-in checks `KotlinCompilerVersion.VERSION` before it touches any FIR class (in a separate class, so
that a missing class cannot fail the registrar), and catches `LinkageError` in its checkers. On a version it
was not built for, it gives one warning and checks nothing, instead of failing the compilation as the
prototype did.

This also ties kasp's own Kotlin upgrades to kasp-check: a Kotlin bump in kasp is done only when kasp-check
compiles and passes with it, or kasp-check is released later.

## Open decisions

1. **Approach.** The FIR checker plug-in (recommended), the test-time check only (no coupling, no positions,
   no checks without a test), or the bytecode goal.
2. **Fragment contract.** Document that each `rules`/`+=`/`+` text holds whole statements and check the first
   statement of fragments (recommended), or never check a fragment's first statement.
3. **Severity.** Findings as errors that fail the build (recommended, with per-kind `@Suppress` and an option
   to downgrade), or warnings.
4. **Undefined predicates.** Never reported (recommended), or an opt-in warning in closed scopes.
5. **Mapping.** A second implementation with a differential test (recommended), or refactoring `Mapper` onto
   an abstract class model shared with the plug-in.
6. **Kotlin versions.** kasp-check built only for kasp's Kotlin version, with a guard that disables it
   elsewhere (recommended), or published variants per Kotlin version.
7. **Releases.** kasp-check released with kasp under the same version (recommended), or on its own schedule
   so that a Kotlin bump in kasp does not wait for it.
8. **Scope of stage 1.** Also check `Kasp.solve(text)`, sessions and assumption strings (as planned above), or
   modules only.

Decided for stage 1: the FIR checker plug-in in `kasp-check`; the fragment contract, documented on `rules`,
`+=` and `+`; errors with per-kind `@Suppress` and an option to downgrade them; undefined predicates never
reported; built only for kasp's Kotlin version, switched off with a warning elsewhere; released with kasp;
modules only. Decision 5 waits for stage 2.

## Stage 1 as built

What stage 1 checks is in the [README](../README.md#checking-module-text-at-compile-time-optional). Where it
differs from the design above:

- **Text calls.** Only `AspModule.rules`, `+=` and `+` (decision 8). `Kasp.solve`, `parse`, `ground`,
  `session`, `AspSession.add` and assumption strings are not checked.
- **Diagnostics.** `KASP_SYNTAX`, `KASP_UNSAFE_RULE`, `KASP_GROUNDING` (an aggregate without a comparison),
  `KASP_NAVIGATION` (a navigation atom in a head), and two warnings: `KASP_INCOMPLETE` for a text that ends
  inside a statement, and `KASP_CHECK_FAILED` if the plug-in throws on a text (a bug, a compiler it does
  not fit, or a `StackOverflowError` of kasp's parser on a term nested hundreds deep), so that it never
  fails a compilation by itself. A call that resolves with an error (`rules(5)`) is not a text. A nested aggregate and `#include` are syntax
  errors in kasp's parser, so they come as `KASP_SYNTAX`. K2 drops warnings from a file with errors unless
  `-Xreport-all-warnings` is given.
- **Constants with variables.** kasp accepts `#const n = X.`, and then `p(X) :- q(n).` is safe in the
  module although it is unsafe alone. A statement is therefore not reported as unsafe if a constant occurs
  where it could bind a variable: in a positive atom, an equality or an aggregate or choice condition.
  The "independent of constants" assumption above was wrong for this case.
- **Split statements.** Instead of module scopes (not built before stage 2), the unit is the compilation:
  if any module text in any file of it ends inside a statement, string or comment, that text gets the
  `KASP_INCOMPLETE` warning and no other text of the compilation is checked. A module can be passed to a
  function in another file, so a file is not enough (review finding). Checking all but the first statement
  of the other texts, as planned, gave false errors in the differential test: a text that continues another
  may start inside a string, a comment or a navigation path, so where its statements end is unknown too.
  A text that ends inside a statement is always a warning, also when the next text completes the statement,
  and its last statement is not checked. `@Suppress("KASP_INCOMPLETE")` hides the warning but the checks
  stay off. After a hole that is not numeric, a text counts as ending inside a statement only when that
  cannot depend on the hole's value, which is taken to open or close no string, comment or bracket: the
  known rest after the hole, read alone, ends inside a statement and holds no `"`, `%`, `[` or `]`, and the
  whole text with each such hole as a space ends inside a statement too, with its last token in that rest
  (not in a comment that known text before the hole began). So `"$s p(X) :- q(X),"` ends inside
  a statement, and `person("$name").` and `%* about $who *% p.` do not. (63048c7 read the rest alone
  only, which gave false warnings for a hole in an ASP string or comment, and with them switched off the
  checks of the whole compilation: second review.) A hole made by trimming a text with a hole in it, whose
  known parts hold one of those characters, makes the end unknown. Not seen: a text that ends with such a
  hole, a value that opens or closes a string, comment or bracket (`$header` ending in a `%` comment), and
  a `"` or `%` after the hole (`person("$name"). p(X) :- q(X),`). The files are found through the
  session's `FirProvider` (`getFirFilesByPackage` for every package name), read once per compilation.
- **Across compilations.** The contract is what makes the check sound, and it cannot be enforced beyond one
  compilation. A text left open in another compilation (main sources when the tests are compiled, another
  Maven module, a library, a multiplatform module) is not seen, so a text that continues it can get a false
  `KASP_UNSAFE_RULE` without any warning. Incremental compilation (`-Dkotlin.compiler.incremental=true`,
  Gradle's default) shows only the changed files, so a clean build can warn and succeed and the next
  incremental build fail. Nothing is built against this: remembering open texts in a file between builds
  would need a place in the build output that the compiler does not give a plug-in, and an incremental
  build does not recompile the files that continue a changed text anyway. The README says so and gives the
  fix, finishing the statement in the text that starts it; the review's test of it is kept, disabled, in
  `Review18bSpec`.
- **Statement boundaries.** A `.` ends a statement only outside square brackets (navigation paths) and
  outside a dotted column name (`address.city:`). Where the splitter is unsure it keeps two statements
  together, which still parse as in the whole text. The weight of a weak constraint and the `[true]` value of
  `#external` after the `.` belong to the statement. A text that starts with what can be such a value
  (`[x]`) does not have its first statement checked, since it may continue the text before; what follows
  such a value is read as the statement it opens, so that `[false] #external e. [true]` keeps its own value.
  Missed reports that this leaves (no false ones): a text that is only `[true]` after `+"#external e."`
  gets `KASP_INCOMPLETE` and switches off the checks; and `[maybe] p.` right after an `#external` in
  another text, `[true] [e.p](X) :- q(X).` as the first statement of a text, and the `[maybe]` in
  `[true] #external f. [maybe] p.` are not reported.
- **Look-ahead at holes.** kasp's lexer reads one character ahead (`#` before `show`, `.` before `.`,
  `!` before `=`), so a statement or a rejected character right before a hole or at the end of a truncated
  text is not checked either.
- **Text model.** `trimIndent`, `trimMargin` (with a constant prefix), `trim`, `trimStart` and `trimEnd` are
  applied as the standard library does, with a map of offsets. They are not neutral: when more text follows,
  dropping the last line break lets a `%` comment run into it, and dropping white space can join tokens
  (`"d(1. ".trim() + ".2)."` is `d(1..2).`); trimIndent also turns a lone `\r` into a line break (review
  finding; the first version passed over all but `trimMargin`). A numeric hole stands for one non-white
  character, which its text always is to these functions; a hole that is not numeric makes the result
  unknown. That character is `0` for an integer hole and `b` for a `Boolean` one, which then reads as
  `true` and `false` do: as an identifier, so that `[$on]` is an `#external` value and `${b}X` one token.
  Until the third review a `Boolean` hole was `0` too, and `#external on. [$initial]` gave a false
  `KASP_INCOMPLETE` (which switched off the checks) and a following `[false]` a false `KASP_SYNTAX`. Constant `Char`, `Boolean`, integer and `null` values in templates are folded.
- **Options.** `kotlin-maven-plugin` passes `<pluginOptions>` only to plug-ins that ship a Maven extension,
  which kasp-check does not; the options are given as `<args>` with `-P
  plugin:io.kasp.check:severity=warning`. A second option, `versionWarning=false`, leaves out the
  switch-off warning under another Kotlin version, which has no place in the source for `@Suppress`; with
  `-Werror` that warning, `KASP_INCOMPLETE` and `KASP_CHECK_FAILED` fail the build.
- **Version guard.** The registrar compares `KotlinCompilerVersion.VERSION` with the version kasp-check was
  built for (a filtered resource) before it loads any FIR class. Verified with Kotlin 2.4.21: one warning,
  no check, the build succeeds. Kotlin 2.3.21 cannot compile against kasp itself (its `kotlin-reflect`
  2.5.0 dependency), with or without kasp-check.
- **Core entry points** (`@KaspInternalApi`, no behaviour change): `TextCheck.statements(text)` (statement
  ranges by kasp's lexer, what follows the last one, and the offset of the last token), `TextCheck.compileErrors(statements)` (schema-free
  rewriting, core rewriting and `Grounder.compile`, which runs `compileAll`'s checks without grounding),
  `withoutSchemas` in `SchemaRewriter` (named atoms as positional ones, navigation in a body as an atom,
  in a head the mapping error), and `Lexer.tokens`, the tokens read before a lexer error. Two of these touch
  existing code without changing what it does: the lexer now keeps its token list in a field (so that the
  tokens before an error can be read), and `SchemaRewriter` takes the walk over a statement's atoms out
  into `mapAtoms`, which `withoutSchemas` shares; `GroundingGoldenSpec` and kasp's other tests pass
  unchanged. Parse spans were not needed: kasp's parse errors carry a line and column, which map back
  through the text model.
- **Tests.** Snippets compiled in process with the plug-in, with positions (`PluginSpec`); the checking core
  on hand-made texts, and `trimMargin` against the standard library (`StatementChecksSpec`); every program in
  kasp's and kasp-rdf's tests, `examples/` and the README must give no finding, except three in tests that
  expect kasp to reject them (`CorpusSpec`); and random modules split into texts, forms and templates, where
  every reported error must be an error at run time and a syntax error a parse error (`DifferentialSpec`,
  400 modules per build, more with `-Dkasp.fuzz.factor=N -Dkasp.fuzz.seedOffset=K`). Its texts include
  trimmed parts followed by more text, and half its modules are mostly valid. It compiles all cases
  together (where only `KASP_INCOMPLETE` may come, and only for a text that kasp's parser does not read
  on its own at run time, unless a template value holds one of `"%[]*`), then those without such a text;
  templates inside ASP strings and comments, `Boolean` templates as `#external` values and in weak
  constraints, and texts that start with the value of an `#external` in the text before are generated on
  purpose. `Review18Spec`, `Review18bSpec` and `Review18cSpec` hold the reviews' cases; the trimming functions are compared with the standard library over random strings
  with `\r`, tabs, unicode white space and holes.

## Stage 2 as built

Stage 2 checks module texts against the schemas the module gets in the same function. What it reports is in
the [README](../README.md#checking-module-text-at-compile-time-optional). Where it differs from the design
above, and why:

- **Diagnostics.** `KASP_ARITY` (a positional atom with another arity than the schema; and, at the second
  declaration, an `input` or `output` that maps a predicate with another arity than one before it,
  "conflicting mappings"), `KASP_COLUMN` (a column the winning schema does not have; a head atom in named
  notation that leaves out a column that is not generated) and `KASP_SCHEMA` (named notation on a predicate
  that certainly has no schema). The messages are kasp's own, built from `KaspError`. kasp's `UnknownColumn`
  lists the columns and makes no "did you mean" suggestion, so neither does the plug-in. `KASP_MAPPING`
  (a class that kasp cannot map, at its `input` or `output`) is left for stage 3: the plug-in knows these
  failures (`Mapped.Fails`, tested below), but does not report them yet. (Stage 3 reports them.)
- **Module scopes.** The plug-in follows a module only through the simplest forms, and every other way the
  module value flows is an escape. A scope is the statements of the lambda of `aspModule { }`, and of the block
  of a local `val` whose initializer is the `aspModule(...)` or `AspModule(...)` call itself; calls of members
  chained directly on the result of `aspModule { }` count too. A statement counts if it is a chain of calls of
  `AspModule`'s members rooted at the module (`input(...)`, `this.schema(...)`, `source(...).input(...)`,
  `m += "..."`), also as the initializer of a local `val` or the value of a `return` when the chain does not
  return the module (`val r = m.output<T>("p")`, `m.solve()` as the last line of `kasp { }`), or an `if`,
  `when`, loop or `try` whose value is not used and whose conditions do not mention the module, whose blocks are
  read the same way. The members are the text calls, `input`, `output`, `schema`, `source` and its kin,
  `facts`, `constant`, the settable `pushDown` and `joinValuesLimit`, and `solve`, `program`, `first`,
  `selection` and `session`, which count as solving. Any other reference to the module is an **escape**: an
  alias, a lambda that captures it (`run`, `forEach`, `also`, `apply`, ...), an argument, an extension receiver
  (`fromTable`), an `if`, `when`, `try` or elvis that yields it, a `return` of it, another member. A module
  returned by `aspModule { }` without a chained call that does not return it escapes after its last statement.
  A scope without escapes is **closed**.
- **Order of events.** Declarations, texts, escapes, solves and returns are numbered in the order they run,
  not by source offset: a receiver before the call made on it, a call's arguments before the call, the lambda
  before the `val`'s block. A first version compared source offsets, which gave false errors: chained calls
  share their start offset (`source("p", listOf("y")) { ... }.input("p", ...)` registers the source first), and
  a declaration or escape in an argument (`input("p", load(this))`) runs before the call that holds it.
- **What the review found.** Besides the order of events, the first version followed aliases (`val m = this`,
  a `val` initialised by an `if`, `when` or `try`), which gave false errors when the alias could hold another
  module, and it lost the uses of a `val` holding `aspModule { }.constant(...)` or the subject of a `when`
  (the scope looked closed, so a declaration made through the `val` went unseen and the stage-1 rule for open
  texts was softened wrongly). It also never analysed `AspModule()` scopes: in K2 a constructor's callable
  name is the class name, not `<init>`. All of these are now escapes or fixed, and `Review18dSpec` keeps the
  review's cases. A read-through of the rework found one more: the uses of `val m = aspModule { ... }.constant(...)`
  (or `AspModule().input(...)`) were read as a scope of their own, a new module without what the lambda or the
  chain declared, which gave a false column error when that declaration came first. Only a `val` whose
  initializer is the call that makes the module is a scope now. Two more probes in `Review18dSpec` cover it;
  the differential test now writes such `val`s too, but it did not find the bug with the fix taken out (1,500
  modules), as it needs two inputs of one predicate with one arity and different columns, the first through
  the chain, and a text using a column only the first has.
- **Certain declarations.** A declaration is relied on for a text at place `at` if it is a statement of the
  scope's own blocks (not inside an `if`, `when`, loop or `try`), and either it comes before `at` (and no
  `return` can leave the lambda before it, unless the text is in the lambda too, after that `return`), or
  nothing before it escapes, solves the module or returns from the lambda. The differential test found the
  second half of the first case: a declaration after `if (f) return@aspModule` inside the lambda, and a text
  added to the `val` that holds the module after the lambda, gave a false error.
- **Arity** comes from a certain `input` or `output` if every known `input` and `output` of the scope
  that registers the predicate gives it one arity. That holds in open scopes too, as the design says: two
  registrations of one predicate with two arities always fail in `collectSchemas`, whichever comes first.
  From `schema(...)` it is taken only in a closed scope where every `schema` call that may be for the
  predicate is for it with the same columns: a later `schema` call, in a caller, replaces an earlier one.
  The design table allowed `schema` in open scopes too, which was wrong.
- **Columns and head columns** need the schema that wins. That is the first certain `input` that registers
  the predicate if no escape and no source comes before it and every input before it is known and registers
  the predicate with the same columns or not at all. Otherwise, in a closed scope with no input or source
  that may register the predicate, it is the first certain `output` (with every output known), and then a
  declared schema as above. This is narrower than the design, which wanted every declaration of the
  predicate to be certain. An input that comes first wins whatever else is added later, so a later escape
  does not matter.
- **No schema** (`KASP_SCHEMA`): a closed scope where no declaration may register the predicate. A source
  with a predicate that is not a constant, an input of an unknown type or under another `Mapper` may
  register anything.
- **Conflicts** are reported at an `input` or `output` (a statement of the scope, with known
  registrations) that registers a predicate with another arity than an `input` or `output` before it in
  kasp's order (inputs in code order, then outputs) that is certain when it runs. A first version ignored a
  `return` between the two; the snippet test `conflictAfterReturn` keeps that case. Conflicts with
  `schema(...)` and sources are not checked.
- **Not checked**: navigation atoms (stage 3), `#show` (kasp does not check it either), the columns of
  sources (`source(p, columns)`, `fromTable`, `fromQuery`, `fromSparql`, `fromGraph`: read when the module
  is solved), sessions and `session.add { }`, predicates that are not constants, modules with another
  `Mapper` (a class may be a basic value through a codec), and types the plug-in does not read (below).
- **Mapping without reflection** is the design's first option: `MappingModel` (in `io.kasp.check`, no
  compiler classes) mirrors `Mapper.buildMapping`, `keyColumnsOf`, `shapeOf` and `AspModule.collectSchemas`
  case by case over a small class model; `FirClasses` builds that model from FIR. The result is three-valued.
  A class is **unknown**, which skips every check that needs it, if it is not a Kotlin class of this
  compilation (a library, another Maven module, the JDK: their annotations and properties are not read),
  local, inner, a value class, an `expect` class, an object or annotation, or a subclass of a Java class; if
  a plain constructor parameter may match a property declared in a supertype or the class body; or if an
  annotation argument is not a constant. A type parameter is unknown at the call (`input("box", values)`
  with `values: List<Box<T>>`) and unsupported inside a class, as for kasp. Kotlin's built-in interfaces
  (`List`, `Set`, `Map`, ...) are read as interfaces without a constructor, which is what kotlin-reflect sees.
  Where kasp's `Mapper` would not finish (a class whose key embeds itself), the plug-in gives up too.
- **Closed scopes and split statements.** Stage 1 switches off every text of a compilation when one text in
  it ends inside a statement. A closed scope cannot receive a text from anywhere else, so its texts are now
  checked unless one of them is the open one; the warning itself is unchanged. This is the only softening:
  an open scope still switches off with the compilation.
- **Core entry points** (`@KaspInternalApi`, no behaviour change): `TextCheck.atoms(statement)` (the atoms
  that `validateArities` and the rewriter visit, with whether each is in a head), `TextCheck.sites(text)` (the
  offsets of predicate names, their arities per argument vector and the names and offsets of named columns,
  by a token scan, to place findings), and `TextCheck.schemas(inputs, outputs)` for the comparison test,
  which builds a module from types and returns what `collectSchemas` makes of it. `collectSchemas` became
  `internal` instead of `private` for that.
- **Test hook.** With the system property `kasp.check.dumpSchemas` set to a file, the plug-in appends what
  it computed for every `input` and `output` (known registrations, a certain failure or why it does not
  know). Only the tests set it.
- **Tests.**
  - `SchemaPluginSpec`: snippets with positions (arities, columns, heads, entities and references,
    outputs with generated ids, maps, declared schemas, conflicts, text before the input, a return in the
    lambda), and a file of modules where kasp may accept the text or the plug-in cannot be sure (branches,
    escapes, solving, returns, parameters, custom mapper, open scopes, generics, reified and non-constant
    predicates, conflicts in branches or after a return).
  - `MapperComparisonSpec`: a hand-made corpus (about 55 declarations: basic values, enums, embedded values,
    entities with `@AspId`, `@Id` and `@EmbeddedId`, references, associations through every annotation,
    maps, `@AspColumn` and JPA names on parameter, property, field and getter, transient parameters, codecs,
    nullable types, type aliases, generics, interfaces, objects, value classes, Java and library classes,
    failures) and 60 random sets of classes, each declared as an `Iterable` input, a `Map` input and an output.
    The plug-in's schemas are compared with what kasp's `collectSchemas` makes of the compiled classes:
    equal where known, `ArityMismatch` where the plug-in's registrations conflict, `MappingError` where it
    says the mapping fails. About 690 declarations per build (323 known, 311 failing, 35 unknown); two more
    seeds at four times the size (about 5,000 declarations) showed no difference, and after the review three
    more (about 2,500 declarations each, at most 9 % unknown). Agreeing is not enough: a
    plug-in that gave up on enums would still agree, so the test also names the corpus declarations that must
    be known (33) or certain to fail (8), and allows at most a tenth of all declarations to be unknown.
  - `SchemaDifferentialSpec`: 300 random modules over random classes, in each of the four forms
    (`aspModule { }`, with calls chained on its result, `val m = AspModule()`, `val m = aspModule { }`, the
    last two in about a third of the cases with calls chained on the initializer, which the plug-in does not follow),
    declaring inputs, outputs, schemas and sources in random order, in branches, after early returns, through
    aliases, in `run { }` and `forEach { }`, passed to helpers that declare more, and extended by the function
    that returns them. Each is built and solved for every value of its two flags, and every statement records
    whether it ran; each finding must fail every run in which its statement ran. Each form must give findings
    in some modules, so a form that is never analysed fails the test. Two soundness bugs came out of it (the
    conflict and the certainty cases above). About a fifth of the modules get findings.
  - `Review18dSpec`: the review's 15 cases (chained and nested calls, `val`s that hold the module indirectly,
    `if` and `try` aliases, `AspModule()` scopes) and two found after it (a `val` holding a chain on the new
    module), each solved by kasp for both values of a flag.
  - `CorpusSpec`: kasp's tests now give five stage-2 findings, each on a module that the test expects kasp
    to reject (listed with what kasp says); the README's Kotlin blocks with modules are compiled with a small
    prelude and must give no finding while the plug-in knows the schemas of `node`, `arc`, `people` and
    `inTeam`.
- **Size and cost.** About 1,350 lines in kasp-check (the design estimated 700: the mapping model and the
  scope analysis each came out about twice as large; the rework after the review moved the scope analysis
  from 390 to 420 lines, as ordering by evaluation took more than the alias handling it replaced), 80 in
  the core, and 1,500 lines of tests (estimated 600), of which 310 are the review's probes. Compiling
  kasp's tests (57 files, 11,000 lines) took about 5 to 8 % longer with the plug-in, stage 1 and 2
  together, half a second or so, within the noise of a loaded machine. The stage-2 tests add about 18
  seconds to kasp-check's build (the mapper comparison 7, the differential test 6, the review's probes 5).

## Stage 3 as built

Stage 3 checks navigation paths and reports the classes kasp cannot map; it also checks the simplest
`session.add { }` increments. What it reports is in the
[README](../README.md#checking-module-text-at-compile-time-optional). Where it differs from the design
above, and why:

- **Diagnostics.** `KASP_NAVIGATION` now also covers a path that kasp's `SchemaRewriter.defineNavigation`
  rejects: an unknown root (`UnknownSchema`), a root that is not a class's ("not mapped to a class") or not an
  entity's, a step that is neither a property nor an association predicate of the class reached
  (`UnknownColumn`, listing the property names as kasp does), a transient step, a step past a basic value, and
  a navigation atom with another arity than its path. kasp reports that last one as `ArityMismatch`; the
  plug-in uses `KASP_NAVIGATION` for every finding about a path, so that one `@Suppress` covers them. The
  finding is placed at the root or step it is about, or at the whole path for the arity (a scan for
  `[a.b...]` in the statement), and at the statement when the scan does not find it. `KASP_MAPPING` reports,
  at an `input` or `output` call, the `MappingError` kasp raises for its class (the message is kasp's:
  "cannot map demo.Bad: ...").
- **Navigation, the model.** `Navigation.check` follows `defineNavigation` step by step over
  `MappingModel`'s class mappings, which now keep each field's kind and name (`Field.Basic`, `Reference`,
  `Embedded`, `Association`, `Transient`). An association step leads to the element's class if the element is
  an entity and the property is not a `Map`; otherwise, like a basic or embedded step, it ends the path with
  its columns as values. The expected arity is the root's key plus the values, or plus the key of the entity
  reached. A reference or entity element whose class mapping the plug-in does not know makes the path unknown.
- **Navigation, the root.** `ModuleScope.root` follows `collectSchemas`: every input makes its predicate and
  its alias roots, the last input winning, and every class mapping registered for a predicate (by an input or
  output, also through references and association elements) makes that predicate a root of itself if nothing
  did before. The path starts from the class mapping of the root's predicate's winning schema. The root is
  certain only in a **closed** scope (an input added by a caller can make the name an alias of another
  predicate), and only if every declaration that may make the name a root is known (type, predicate and
  alias, which must be absent, `null` or a constant string) and certain, the winning schema is certain (stage
  2's rule), and every declaration that may register that predicate first maps the same class: two classes
  with the same columns give the same schema but different paths. A name that no declaration of a closed scope
  may make a root is certainly missing. This is narrower than the design's "closed scope, every class on the
  path mapped"; the probes below show why each condition is needed.
- **Where navigation is not checked.** In an open scope (a module returned from `aspModule { }` included, which
  covers many real modules), in a head (stage 1 reports navigation there anyway), and when a source (`source`,
  `fromTable`, ...) may register the root's predicate. A source with columns that registers the root's predicate first (sources register before outputs, so one
  anywhere in the module counts when only an output maps the class) makes kasp reject every path from that
  predicate ("not mapped to a class"); the plug-in leaves it unknown, a miss that `NavigationProbesSpec`
  records. Also missed: a root whose predicate gets no schema (alias of an `IntArray` or `Map` input), and
  `input("m", mapOf<Int, E>())` where only the full mapping of `E` fails (kasp maps all of `E` when writing facts).
- **Mapping errors** are reported wherever the plug-in sees an `input` or `output` of a known type in a
  module with kasp's own `Mapper`: also inside an `if`, after a `return`, and in open scopes. `collectSchemas`
  maps every input and output each time the module is solved (and when a session is opened or extended), so
  the error is certain whenever the call was made, the same rule as for texts in branches. A declaration whose
  mapping fails is reported before its conflicts.
- **A quirk of kasp's `Mapper`.** The mapper comparison found one stage-2 difference with the new random
  classes: an entity whose `@EmbeddedId` key refers back to the entity. `keyColumnsOf` maps the key's class with
  the entity in `visiting`, and `mapping` returns a cached mapping before it checks `visiting`. Whether the key
  maps (and so the columns of every class that refers to the entity) therefore depends on what the global
  `Mapper.Default` mapped earlier in the JVM. The model now gives up on that case (unknown) and computes key
  mappings as a fresh mapper would. This is a kasp bug worth an issue of its own; the plug-in does not depend on
  how it is fixed.
- **Session increments.** A `session.add { ... }` lambda is a module scope of its own, open from its first
  statement: kasp merges the increment with the session's module (`declarationsWith`), whose declarations the
  plug-in does not track. So only what holds in open scopes is checked: the arity from the increment's own
  certain inputs and outputs before the text, conflicts between them, and `KASP_MAPPING`; not columns, missing
  schemas or navigation. The increment's inputs are mapped by the session's `Mapper`, so the receiver must be
  `Kasp.session(...)` (kasp's own `Mapper`) or `m.session()` on a module scope with kasp's own `Mapper`, called
  directly or held in a local `val` initialized by that call. Any other session (a `var`, a parameter, a helper's
  result) is not checked. `session.add(text)` and `Kasp.session(text)` stay unchecked.
- **Left out: the known source functions.** `fromTable`, `fromQuery`, `fromSparql` and `fromGraph` are
  extension functions that take the module as receiver; they remain escapes, as in stage 2. Treating them as
  members would mean modelling what each registers (their columns come from a database or a query at run time,
  so they only make a predicate's schema unknown) and would buy closedness for modules that use them, nothing
  else. That is more than the "if small" in the brief.
- **Core entry point** (`@KaspInternalApi`, no behaviour change): `TextCheck.rewriteError(inputs, outputs, text)`
  builds a module from types (with aliases) and a text and returns the error `program()` raises, if any. The
  mapper comparison uses it to hold the plug-in's navigation verdicts against kasp.
- **Test hook.** With the system property `kasp.check.dumpNavigation` set to a file, the plug-in appends, for
  every navigation atom it looks at, the statement, `fine`, `unknown` or `error` and the message. Only the tests
  set it. The two random tests also take `kasp.fuzz.dumpDir`, which writes the generated sources there, for
  debugging a failure.
- **Tests.**
  - `NavigationModelSpec`: `Navigation.check` and `ModuleScope.root` on hand-made class mappings (each error,
    association by property and by predicate, maps, embedded values, unknown classes; roots by predicate,
    alias, a referenced entity and an output; the last input winning; open scopes, branches, unknown aliases,
    two classes with the same columns).
  - `NavigationPluginSpec`: snippets with positions for paths, roots, mapping errors and increments, kasp's
    message for each (the snippets are also run and must fail with that message), and a file of modules that
    must stay quiet (open, branches, aliases in branches, escapes, another `Mapper`, generics, a source first,
    twin classes, increments of sessions the plug-in cannot trace or that return early).
  - `NavigationProbesSpec`: 25 probes in the form of `Review18eSpec`, each compiled, run for both values of a
    flag and checked against what kasp does: aliases (later, after the text, in a branch, constant and not,
    through a context parameter, through the `val` after a `return` in the lambda), roots from referenced
    entities and outputs, twin classes, sources, overriding and inherited properties, nullable references and
    embedded values, generic classes, lists of embedded values, maps, collection tables, `@AspAssociation`
    through a type alias, embedded keys, aggregates and negation, codecs, mapping errors in returned modules,
    and increments (a return before the input, another `Mapper`, a `var` session, a helper, the module's own
    declarations). Each control asserts that kasp rejects the snippet and the plug-in reports it.
  - `MapperComparisonSpec` now also compares navigation: 15 hand-made cases and four random paths per random
    class (random roots, aliases and steps, the right arity half the time), each as a closed module, compared
    with `TextCheck.rewriteError`. The plug-in's verdict must equal kasp's where it decides; it must decide more
    than 300 of the about 870 paths, every outcome (each error kind, fine) must occur, and fewer than a quarter
    of the decided count may be unknown or unchecked. In the default run (seed 18) no verdict differed: fine
    17, unknown root 100, unknown step 74, past a basic value 66, not an entity 90, not mapped 26, transient 8,
    arity 15; the rest are declarations that fail to map (413) or that the plug-in does not know (62).
  - `SchemaDifferentialSpec` now generates navigation (roots that are classes' predicates, other predicates
    with or without a schema, and unknown names; random steps, the first mostly from the root's class; and some
    paths aimed at the rare outcomes: a wrong arity, a step past a basic value, a transient property, an unknown
    step), associations with renamed predicates and maps, nullable references, transient properties, classes
    that fail to map, aliases, closed modules solved in place in every form, and session increments (one or two
    `add { }`, the second possibly in a branch, on `Kasp.session` or on a module's session). It asserts minimum
    counts of `KASP_MAPPING` and `KASP_NAVIGATION` findings, of each navigation error kind, of findings in each
    form, and that every finding fails every run in which its statement ran. Default run: 300 modules, 117
    with findings (79 navigation, 31 mapping), every navigation kind between 3 and 37 times.
  - `CorpusSpec`: kasp's tests now give five more findings, each on a module the test expects kasp to reject
    (a recursive tree, a bag, an unknown association step, an arity mismatch of a path, a transient step).
  - **More seeds**, without a false error: both random tests at three times their size with seed offsets 1
    and 2 (about 2,700 navigation paths and 900 modules per run), and the differential test at its default
    size with offsets 0 to 7 (2,400 modules, with the final generator). These runs found two bugs in the
    tests, not in the plug-in (a generated initializer above the JVM's method size, a column list that could
    be empty), and showed that the minimum per navigation kind depended on the seed: before the aimed paths,
    three of four seeds missed a kind.
- **Size and cost.** About 390 lines added to kasp-check's main code (65 removed), of which `Navigation.kt` is
  95, 12 in the core, and about 1,100 lines of tests. The stage-3 tests add about 35 seconds to kasp-check's build (the probes 23,
  the navigation half of the mapper comparison 7, the snippets 2, the differential test a little); the whole
  kasp-check suite takes about two and a half minutes, most of it `CorpusSpec` (67 seconds).

## Prototypes

The prototypes are not in the repository. They lived in the session's scratch directory and used a separate
local Maven repository in front of `~/.m2` (`-Dmaven.repo.local=... -Dmaven.repo.local.tail=~/.m2/repository`),
with the 0.7.0-SNAPSHOT jar installed there only.

- `ksp/`: the KSP probe processor and an app compiled with `ksp-maven-plugin` 0.5.0.
- `fir/plugin`: the checker plug-in; `fir/app`: the demo compiled with it under Kotlin 2.5.0, 2.4.21 and
  2.3.21, with and without the daemon.
- `plain/`: the demo without the plug-in, for the bytecode, the test-time check and the run-time facts above.

The core of the FIR prototype:

```kotlin
class KaspCheckRegistrar : CompilerPluginRegistrar() {           // META-INF/services/...CompilerPluginRegistrar
    override val pluginId: String = "io.kasp.check.probe"
    override val supportsK2: Boolean = true
    override fun ExtensionStorage.registerExtensions(configuration: CompilerConfiguration) {
        FirExtensionRegistrarAdapter.registerExtension(KaspFirRegistrar())
    }
}

class KaspFirRegistrar : FirExtensionRegistrar() {
    override fun ExtensionRegistrarContext.configurePlugin() {
        +::KaspCheckers
        registerDiagnosticContainers(KaspErrors)
    }
}

class KaspCheckers(session: FirSession) : FirAdditionalCheckersExtension(session) {
    override val expressionCheckers: ExpressionCheckers = object : ExpressionCheckers() {
        override val functionCallCheckers: Set<FirFunctionCallChecker> = setOf(AspCallChecker)
    }
}

object AspCallChecker : FirFunctionCallChecker(MppCheckerKind.Common) {
    context(context: CheckerContext, reporter: DiagnosticReporter)
    override fun check(expression: FirFunctionCall) {
        val id = expression.calleeReference.toResolvedCallableSymbol()?.callableId ?: return
        if (id.classId?.asString() == "io/kasp/AspModule" && id.callableName.asString() in TEXT_CALLS) {
            val arg = if (id.callableName.asString() == "unaryPlus") expression.extensionReceiver else expression.arguments.first()
            val text = textOf(arg)                       // pieces: literals with offsets, typed holes
            if (!text.constant) return
            either { parseProgram(text.value) }.onLeft { e ->
                if (e is KaspError.ParseError) {
                    val start = text.offsets[indexOf(text.value, e.line, e.column)]
                    reporter.reportOn(KtOffsetsOnlySourceElement(start, start + 1), KaspErrors.KASP_ASP_ERROR, "ASP syntax: ${e.message}")
                }
            }
            // ... statement by statement: Kasp.ground(statement) for UnsafeRule
        }
        // input/output/schema: expression.typeArguments -> ConeKotlinType -> toRegularClassSymbol -> primary constructor
    }
}
```
