package io.kasp.check.fir

import io.kasp.check.Mapped
import io.kasp.check.MappingModel
import io.kasp.check.ModuleScope
import io.kasp.check.Registration
import io.kasp.check.TypeModel
import org.jetbrains.kotlin.fir.FirElement
import org.jetbrains.kotlin.fir.FirSession
import org.jetbrains.kotlin.fir.declarations.FirAnonymousFunction
import org.jetbrains.kotlin.fir.declarations.FirFile
import org.jetbrains.kotlin.fir.declarations.FirFunction
import org.jetbrains.kotlin.fir.declarations.FirProperty
import org.jetbrains.kotlin.fir.expressions.FirAnonymousFunctionExpression
import org.jetbrains.kotlin.fir.expressions.FirBlock
import org.jetbrains.kotlin.fir.expressions.FirDoWhileLoop
import org.jetbrains.kotlin.fir.expressions.FirStatement
import org.jetbrains.kotlin.fir.expressions.FirVariableAssignment
import org.jetbrains.kotlin.fir.expressions.FirWhenExpression
import org.jetbrains.kotlin.fir.expressions.FirWhileLoop
import org.jetbrains.kotlin.fir.symbols.impl.FirConstructorSymbol
import org.jetbrains.kotlin.fir.expressions.FirExpression
import org.jetbrains.kotlin.fir.expressions.FirFunctionCall
import org.jetbrains.kotlin.fir.expressions.FirLiteralExpression
import org.jetbrains.kotlin.types.ConstantValueKind
import org.jetbrains.kotlin.fir.expressions.FirPropertyAccessExpression
import org.jetbrains.kotlin.fir.expressions.FirQualifiedAccessExpression
import org.jetbrains.kotlin.fir.expressions.FirReturnExpression
import org.jetbrains.kotlin.fir.expressions.FirSpreadArgumentExpression
import org.jetbrains.kotlin.fir.expressions.FirThisReceiverExpression
import org.jetbrains.kotlin.fir.expressions.FirTryExpression
import org.jetbrains.kotlin.fir.expressions.FirVarargArgumentsExpression
import org.jetbrains.kotlin.fir.expressions.resolvedArgumentMapping
import org.jetbrains.kotlin.fir.references.FirResolvedErrorReference
import org.jetbrains.kotlin.fir.references.toResolvedCallableSymbol
import org.jetbrains.kotlin.fir.symbols.FirBasedSymbol
import org.jetbrains.kotlin.fir.symbols.SymbolInternals
import org.jetbrains.kotlin.fir.symbols.impl.FirFunctionSymbol
import org.jetbrains.kotlin.fir.symbols.impl.FirPropertySymbol
import org.jetbrains.kotlin.fir.types.ConeClassLikeType
import org.jetbrains.kotlin.fir.types.FirTypeProjectionWithVariance
import org.jetbrains.kotlin.fir.types.coneType
import org.jetbrains.kotlin.fir.visitors.FirVisitorVoid
import java.util.IdentityHashMap

/**
 * Finds the module scopes of a compilation ([session]) and what they show (see [ModuleScope]). The plug-in follows a
 * module only through the simplest forms: the statements of the lambda given to `aspModule { }`, and the statements
 * of the block of a local `val` whose initializer is the `aspModule(...)` or `AspModule(...)` call itself. A statement
 * counts if it is a chain of calls of `AspModule`'s members on the module (`input(...)`, `source(...).input(...)`,
 * `m += "..."`, `val r = m.output<T>("p")`), or an `if`, `when`, loop or `try` whose value is not used, whose blocks
 * are read the same way (their declarations are not certain). The result of `aspModule { }` may be held in such a
 * `val` or have such calls chained on it. Every other reference to the module (an alias, a lambda that captures it,
 * an argument, an `if` or `try` that yields it, a `return`) is an escape. Events are numbered in the order they run:
 * a receiver before its call, a call's arguments before the call.
 */
@OptIn(SymbolInternals::class)
internal class ModuleScopes(private val session: FirSession) {
    private val classes = FirClasses(session)
    private val model = MappingModel()
    private val parents = IdentityHashMap<FirFile, IdentityHashMap<FirElement, FirElement>>()
    private val analyses = IdentityHashMap<FirFunctionCall, Analysis?>()

    /** A scope with the texts it adds (each with the place in the order of events its checks are made at) and its declaration calls. */
    class Analysis(
        val scope: ModuleScope,
        val texts: IdentityHashMap<FirFunctionCall, Int>,
        val declarations: IdentityHashMap<FirFunctionCall, ModuleScope.Declaration>,
    )

    /** The scope of the module that [call], a call of a member of `AspModule` in [file], is made on, if the plug-in follows it. */
    fun analysisOf(call: FirFunctionCall, file: FirFile): Analysis? {
        val parents = parentsOf(file)
        val origin = originOf(call.dispatchReceiver ?: return null, call, parents, 0) ?: return null
        if (analyses.containsKey(origin)) return analyses[origin]
        return Analyzer(origin, parents).run().also { analyses[origin] = it }
    }

    private fun parentsOf(file: FirFile): IdentityHashMap<FirElement, FirElement> = parents.getOrPut(file) {
        val map = IdentityHashMap<FirElement, FirElement>()
        file.accept(object : FirVisitorVoid() {
            private val stack = ArrayList<FirElement>()
            override fun visitElement(element: FirElement) {
                stack.lastOrNull()?.let { map.putIfAbsent(element, it) }
                stack += element
                element.acceptChildren(this)
                stack.removeAt(stack.size - 1)
            }
        })
        map
    }

    /** The `aspModule` call or `AspModule` constructor call that made the module [e] is, if the plug-in can tell. */
    private fun originOf(e: FirExpression, at: FirElement, parents: Map<FirElement, FirElement>, depth: Int): FirFunctionCall? {
        if (depth > MAX_DEPTH) return null
        return when (e) {
            is FirThisReceiverExpression -> {
                val bound = e.calleeReference.boundSymbol ?: return null
                var x: FirElement? = at
                while (x != null && !(x is FirAnonymousFunction && (x.symbol == bound || x.receiverParameter?.symbol == bound))) x = parents[x]
                val lambda = x as? FirAnonymousFunction ?: return null
                var y = parents[lambda]
                while (y != null && y !is FirFunctionCall) y = parents[y]
                (y as? FirFunctionCall)?.takeIf { (isAspModule(it) || isIncrement(it)) && lambdaOf(it) === lambda }
            }
            is FirPropertyAccessExpression -> {
                if (e.explicitReceiver != null) return null
                val property = (e.calleeReference.toResolvedCallableSymbol() as? FirPropertySymbol)?.fir ?: return null
                // Only a val whose initializer makes the module: one that holds the result of a chain on it would be
                // read as a new module, without what the chain declared.
                (property.initializer as? FirFunctionCall)?.takeIf { (isAspModule(it) || isConstructor(it)) && holderOf(it, parents) === property }
            }
            is FirFunctionCall -> when {
                isAspModule(e) || isConstructor(e) -> e
                member(e) in RETURNS_MODULE -> originOf(e.dispatchReceiver ?: return null, e, parents, depth + 1)
                else -> null
            }
            else -> null
        }
    }

    /** The local `val` whose initializer is [origin] itself, as a statement of a block. */
    private fun holderOf(origin: FirFunctionCall, parents: Map<FirElement, FirElement>): FirProperty? =
        (parents[origin] as? FirProperty)?.takeIf { it.initializer === origin && it.isLocal && !it.isVar && it.delegate == null && parents[it] is FirBlock }

    private inner class Analyzer(private val origin: FirFunctionCall, private val parents: Map<FirElement, FirElement>) {
        private val increment = isIncrement(origin)
        private val lambda: FirAnonymousFunction? = if (isAspModule(origin) || increment) lambdaOf(origin) else null
        private val holder: FirProperty? = if (increment) null else holderOf(origin, parents)
        private val mapperDefault = if (increment) sessionMapperDefault(origin, parents) else defaultMapper(origin)
        private val receivers: Set<FirBasedSymbol<*>> = listOfNotNull<FirBasedSymbol<*>>(lambda?.symbol, lambda?.receiverParameter?.symbol).toSet()

        private val declarations = ArrayList<ModuleScope.Declaration>()
        private val calls = IdentityHashMap<FirFunctionCall, ModuleScope.Declaration>()
        private val texts = IdentityHashMap<FirFunctionCall, Int>()
        private val escapes = ArrayList<Int>()
        private val solves = ArrayList<Int>()
        private val returns = ArrayList<Int>()
        private var events = 0
        private var lambdaEnd = 0
        private var inLambda = false

        private fun next() = events++

        fun run(): Analysis? {
            if (increment && lambda == null) return null
            if (!isAspModule(origin) && !increment && holder == null) return null
            if (lambda == null && blockArgument(origin) != null) escapes += next()
            // An increment of a session adds to declarations the plug-in does not follow: those of the session's
            // module and of earlier increments. Its scope is open from the start.
            if (increment) escapes += next()
            inLambda = true
            lambda?.body?.statements?.let { block(it, topLevel = true, used = false) }
            inLambda = false
            lambdaEnd = events
            if (holder != null) {
                val block = parents[holder] as FirBlock
                val after = block.statements.dropWhile { it !== holder }.drop(1)
                block(after, topLevel = true, used = parents[block] !is FirFunction)
            } else if (!increment) {
                result()
            }
            val scope = ModuleScope(declarations, escapes, solves, returns, if (lambda != null) 0 until lambdaEnd else null, model::mappingOf)
            return Analysis(scope, texts, calls)
        }

        /** The calls of `AspModule`'s members chained on the result of `aspModule { }`; after them the module escapes, if they return it. */
        private fun result() {
            var x: FirFunctionCall = origin
            while (true) {
                val p = parents[x] as? FirFunctionCall
                if (p == null || p.dispatchReceiver !== x || member(p) == null) break
                calls(listOf(p), topLevel = true)
                if (member(p) !in RETURNS_MODULE) return
                x = p
            }
            escapes += next()
        }

        private fun block(statements: List<FirStatement>, topLevel: Boolean, used: Boolean) {
            statements.forEachIndexed { i, s -> statement(s, topLevel, used && i == statements.lastIndex) }
        }

        /** One statement of the scope; [used] if its value is used (the last statement of a block that yields a value). */
        private fun statement(s: FirStatement, topLevel: Boolean, used: Boolean) {
            // The last statement of the lambda, which returns Unit: its value is dropped.
            if (s is FirReturnExpression && s.target.labeledElement === lambda && s === lambda?.body?.statements?.lastOrNull()) {
                return statement(s.result, topLevel, used = false)
            }
            // A chain on the module, as a statement, the initializer of a local val or the value of a return: the value
            // goes on only if the last call returns the module.
            val value = when {
                s is FirProperty && s.isLocal && s.delegate == null -> s.initializer
                s is FirReturnExpression -> s.result
                else -> s
            }
            val chain = (value as? FirFunctionCall)?.let(::chain)
            if (chain != null) {
                calls(chain, topLevel)
                if (member(chain.last()) in RETURNS_MODULE && (s is FirProperty || s is FirReturnExpression || used)) escapes += next()
                if (s is FirReturnExpression && s.target.labeledElement === lambda) returns += next()
                return
            }
            if (s is FirVariableAssignment && harmless(s)) return
            val blocks = if (used) null else controlFlow(s)
            if (blocks != null && !refers(s, blocks) && !leaves(s, blocks)) {
                for (b in blocks) block(b.statements, topLevel = false, used = false)
                return
            }
            if (leaves(s)) returns += next()
            if (refers(s)) escapes += next()
        }

        /** The blocks of an `if`, `when`, loop, `try` or desugared `for`; the rest of it holds its conditions. */
        private fun controlFlow(s: FirStatement): List<FirBlock>? = when (s) {
            is FirWhenExpression -> s.branches.map { it.result }
            is FirWhileLoop -> listOf(s.block)
            is FirDoWhileLoop -> listOf(s.block)
            is FirTryExpression -> listOf(s.tryBlock) + s.catches.map { it.block } + listOfNotNull(s.finallyBlock)
            is FirBlock -> listOf(s)
            else -> null
        }

        /** `pushDown = ...` or `joinValuesLimit = ...` on the module. */
        private fun harmless(s: FirVariableAssignment): Boolean {
            val target = s.lValue as? FirQualifiedAccessExpression ?: return false
            val receiver = target.dispatchReceiver ?: return false
            return member(target) in PROPERTIES && isModule(receiver) && (target.explicitReceiver == null || target.explicitReceiver === receiver) && !refers(s.rValue)
        }

        /** The calls of `AspModule`'s members that [e] chains on the module, innermost first; null if it is not such a chain. */
        private fun chain(e: FirFunctionCall): List<FirFunctionCall>? {
            val chain = ArrayList<FirFunctionCall>()
            var x: FirFunctionCall = e
            repeat(MAX_DEPTH) {
                if (member(x) == null || chain.isNotEmpty() && member(x) !in RETURNS_MODULE) return null
                chain.add(0, x)
                val receiver = x.dispatchReceiver ?: return null
                if (isModule(receiver)) return chain
                x = receiver as? FirFunctionCall ?: return null
            }
            return null
        }

        private fun isModule(e: FirExpression): Boolean = when (e) {
            is FirThisReceiverExpression -> receivers.any { it == e.calleeReference.boundSymbol }
            is FirPropertyAccessExpression -> holder != null && e.explicitReceiver == null && e.calleeReference.toResolvedCallableSymbol() == holder.symbol
            else -> false
        }

        /** Whether [e] refers to the module anywhere inside, [skip] aside. */
        private fun refers(e: FirElement, skip: List<FirBlock> = emptyList()): Boolean = any(e, skip) { it is FirExpression && isModule(it) }

        /** Whether [e] holds a `return` out of the `aspModule { }` lambda, [skip] aside. */
        private fun leaves(e: FirElement, skip: List<FirBlock> = emptyList()): Boolean =
            lambda != null && any(e, skip) { it is FirReturnExpression && it.target.labeledElement === lambda }

        private fun any(e: FirElement, skip: List<FirBlock>, predicate: (FirElement) -> Boolean): Boolean {
            var found = false
            e.accept(object : FirVisitorVoid() {
                override fun visitElement(element: FirElement) {
                    if (found || skip.any { it === element } && element !== e) return
                    if (predicate(element)) found = true else element.acceptChildren(this)
                }
            })
            return found
        }

        /** The calls of a chain on the module, in the order they run, each after its arguments. */
        private fun calls(chain: List<FirFunctionCall>, topLevel: Boolean) {
            for (call in chain) {
                val arguments = call.argumentList.arguments + listOfNotNull(
                    call.extensionReceiver?.takeIf { it !== call.dispatchReceiver },
                    call.explicitReceiver?.takeIf { it !== call.dispatchReceiver },
                )
                if (arguments.any(::leaves)) returns += next()
                if (arguments.any(::refers)) escapes += next()
                val at = next()
                when (member(call)) {
                    "rules", "plusAssign", "unaryPlus" -> texts[call] = at
                    "input" -> input(call).let { (mapped, predicate) ->
                        declare(call, at, topLevel, ModuleScope.Kind.INPUT, dumped(call, mapped), roots = roots(call, predicate), failure = mapped)
                    }
                    "output" -> output(call).let { mapped -> declare(call, at, topLevel, ModuleScope.Kind.OUTPUT, dumped(call, mapped), failure = mapped) }
                    "schema" -> declare(call, at, topLevel, ModuleScope.Kind.SCHEMA, schema(call))
                    "source", "selectiveSource", "joiningSource", "lazySource" ->
                        declare(call, at, topLevel, ModuleScope.Kind.SOURCE, null, argument(call, "predicate")?.let { constantString(it, session) })
                    "facts", "constant" -> Unit
                    "solve", "program", "first", "selection", "session" -> solves += at
                    else -> escapes += at
                }
            }
        }

        /**
         * The registrations of [mapped], if known; written to the file named by the system property
         * `kasp.check.dumpSchemas`, if it is set, for the test that compares them with kasp's.
         */
        private fun dumped(call: FirFunctionCall, mapped: Mapped<List<Registration>>): List<Registration>? {
            DUMP?.let { file ->
                val target = argument(call, "relation") as? FirFunctionCall ?: call
                val predicate = argument(target, "predicate")?.let { constantString(it, session) } ?: "?"
                val line = when (mapped) {
                    is Mapped.Known -> "known\t" + mapped.value.joinToString(";") { r -> "${r.predicate}:${r.columns.joinToString(",")}|${r.generated.sorted().joinToString(",")}" }
                    is Mapped.Fails -> "fails\t${mapped.message}"
                    is Mapped.Unknown -> "unknown\t${mapped.reason}"
                }
                synchronized(ModuleScopes) { java.io.File(file).appendText("$predicate\t${line.replace('\n', ' ')}\n") }
            }
            return (mapped as? Mapped.Known)?.value
        }

        private fun declare(
            call: FirFunctionCall,
            at: Int,
            topLevel: Boolean,
            kind: ModuleScope.Kind,
            registrations: List<Registration>?,
            predicate: String? = null,
            roots: List<Pair<String, String>>? = emptyList(),
            failure: Mapped<List<Registration>>? = null,
        ) {
            val d = ModuleScope.Declaration(kind, at, at, topLevel, inLambda, registrations, predicate, roots, (failure as? Mapped.Fails)?.message)
            declarations += d
            calls[call] = d
        }

        /** The schemas an `input` or `output` registers, if the module has the default `Mapper`. */
        private inline fun mapped(block: () -> Mapped<List<Registration>>): Mapped<List<Registration>> =
            if (!mapperDefault) Mapped.Unknown("the module has another Mapper") else block()

        /**
         * The schemas an `input` registers, by its overload: `Iterable<T>`, `Map<K, V>`, `T` or `input(values)`; and
         * its predicate, if known.
         */
        private fun input(call: FirFunctionCall): Pair<Mapped<List<Registration>>, String?> {
            val unknown = Mapped.Unknown("the input is not known")
            val function = call.calleeReference.toResolvedCallableSymbol() as? FirFunctionSymbol<*> ?: return unknown to null
            val parameters = function.valueParameterSymbols.map { it.name.asString() }
            val types = call.typeArguments.map { (it as? FirTypeProjectionWithVariance)?.typeRef?.coneType ?: return unknown to null }
            fun model(i: Int): TypeModel = classes.type(types.getOrNull(i) ?: return TypeModel.Unknown("no type argument"), inClass = false)
            val values = function.valueParameterSymbols.getOrNull(1)?.resolvedReturnType as? ConeClassLikeType
            if (!mapperDefault) return Mapped.Unknown("the module has another Mapper") to null
            if (parameters == listOf("values", "alias")) {
                return when (val p = model.predicateOf(model(0))) {
                    is Mapped.Known -> model.registrations(p.value, model(0)) to p.value
                    is Mapped.Fails -> p to null
                    is Mapped.Unknown -> p to null
                }
            }
            val predicate = argument(call, "predicate")?.let { constantString(it, session) }
                ?: return Mapped.Unknown("the predicate is not a constant") to null
            val mapped = when {
                parameters.getOrNull(1) == "value" -> model.registrations(predicate, model(0))
                values?.lookupTag?.classId?.asString() == MappingModel.MAP -> model.mapRegistrations(predicate, model(0), model(1))
                values?.lookupTag?.classId?.asString() == MappingModel.ITERABLE -> model.registrations(predicate, model(0))
                else -> unknown
            }
            return mapped to predicate
        }

        /**
         * The names an `input` of [predicate] makes navigation roots of, with the predicate each stands for: the
         * predicate, and the alias if one is given (`AspModule.collectSchemas`). Null if the predicate or the alias
         * is not known.
         */
        private fun roots(call: FirFunctionCall, predicate: String?): List<Pair<String, String>>? {
            predicate ?: return null
            val alias = when (val a = argument(call, "alias")) {
                null -> null
                is FirLiteralExpression if a.kind == ConstantValueKind.Null -> null
                else -> constantString(a, session) ?: return null
            }
            return listOfNotNull(predicate to predicate, alias?.let { it to predicate })
        }

        /** The schemas an `output` registers: `output<T>(predicate)` or `output(relation<T>(predicate))`. */
        private fun output(call: FirFunctionCall): Mapped<List<Registration>> {
            val unknown = Mapped.Unknown("the output is not known")
            val function = call.calleeReference.toResolvedCallableSymbol() as? FirFunctionSymbol<*> ?: return unknown
            val overload = function.valueParameterSymbols.map { it.name.asString() }
            val target = if (overload == listOf("relation")) argument(call, "relation") as? FirFunctionCall ?: return unknown else call
            if (target !== call) {
                val id = target.calleeReference.toResolvedCallableSymbol()?.callableId ?: return unknown
                if (id.classId != null || id.packageName.asString() != "io.kasp" || id.callableName.asString() != "relation") return unknown
            }
            val cone = (target.typeArguments.singleOrNull() as? FirTypeProjectionWithVariance)?.typeRef?.coneType ?: return unknown
            val type = classes.type(cone, inClass = false)
            return mapped {
                val predicate = argument(target, "predicate")?.let { constantString(it, session) }
                when {
                    predicate != null -> model.registrations(predicate, type)
                    argument(target, "mapper") == null && target !== call -> when (val p = model.predicateOf(type)) {
                        is Mapped.Known -> model.registrations(p.value, type)
                        is Mapped.Fails -> p
                        is Mapped.Unknown -> p
                    }
                    else -> Mapped.Unknown("the predicate is not a constant")
                }
            }
        }

        private fun schema(call: FirFunctionCall): List<Registration>? {
            val predicate = argument(call, "predicate")?.let { constantString(it, session) } ?: return null
            val columns = when (val c = argument(call, "columns")) {
                null -> emptyList()
                is FirVarargArgumentsExpression -> c.arguments.map { a ->
                    if (a is FirSpreadArgumentExpression) return null
                    constantString(a, session) ?: return null
                }
                else -> return null
            }
            return listOf(Registration(predicate, columns, emptySet()))
        }
    }

    private fun argument(call: FirFunctionCall, name: String): FirExpression? =
        call.resolvedArgumentMapping?.entries?.firstOrNull { it.value.name.asString() == name }?.key

    private fun blockArgument(call: FirFunctionCall): FirExpression? = argument(call, "block")

    private fun lambdaOf(call: FirFunctionCall): FirAnonymousFunction? =
        ((if (isIncrement(call)) argument(call, "increment") else blockArgument(call)) as? FirAnonymousFunctionExpression)?.anonymousFunction

    /** Whether [call] is `AspSession.add { }`, with a module increment. */
    private fun isIncrement(call: FirFunctionCall): Boolean {
        if (call.calleeReference is FirResolvedErrorReference) return false
        val function = call.calleeReference.toResolvedCallableSymbol() as? FirFunctionSymbol<*> ?: return false
        val id = function.callableId
        return id.classId?.asString() == "io/kasp/AspSession" && id.callableName.asString() == "add" &&
            function.valueParameterSymbols.map { it.name.asString() } == listOf("increment")
    }

    /**
     * Whether the session that `add` is called on ([add]) has the default `Mapper`, which its increments get: the
     * session is a local `val` initialised by, or is itself, `Kasp.session(...)` or `m.session(...)` on a module `m`
     * made by `aspModule(...)` or `AspModule(...)` with the default `Mapper` (a module's `Mapper` never changes).
     */
    private fun sessionMapperDefault(add: FirFunctionCall, parents: Map<FirElement, FirElement>): Boolean {
        val made = when (val receiver = add.dispatchReceiver) {
            is FirFunctionCall -> receiver
            is FirPropertyAccessExpression -> {
                if (receiver.explicitReceiver != null) return false
                val property = (receiver.calleeReference.toResolvedCallableSymbol() as? FirPropertySymbol)?.fir ?: return false
                if (!property.isLocal || property.isVar || property.delegate != null) return false
                property.initializer as? FirFunctionCall ?: return false
            }
            else -> return false
        }
        if (made.calleeReference is FirResolvedErrorReference) return false
        val id = made.calleeReference.toResolvedCallableSymbol()?.callableId ?: return false
        if (id.callableName.asString() != "session") return false
        return when (id.classId?.asString()) {
            "io/kasp/Kasp" -> true
            "io/kasp/AspModule" -> originOf(made.dispatchReceiver ?: return false, made, parents, 0)?.let { defaultMapper(it) } ?: false
            else -> false
        }
    }

    /** Whether the module made by [call] has the default `Mapper`: none is given, or `Mapper.Default`. */
    private fun defaultMapper(call: FirFunctionCall): Boolean {
        val mapper = argument(call, "mapper") ?: return true
        val id = (mapper as? FirPropertyAccessExpression)?.calleeReference?.toResolvedCallableSymbol()?.callableId ?: return false
        return id.classId?.asString() == "io/kasp/mapping/Mapper.Companion" && id.callableName.asString() == "Default"
    }


    private fun isAspModule(call: FirFunctionCall): Boolean {
        if (call.calleeReference is FirResolvedErrorReference) return false
        val id = call.calleeReference.toResolvedCallableSymbol()?.callableId ?: return false
        return id.classId == null && id.packageName.asString() == "io.kasp" && id.callableName.asString() == "aspModule"
    }

    private fun isConstructor(call: FirFunctionCall): Boolean {
        if (call.calleeReference is FirResolvedErrorReference) return false
        val id = call.calleeReference.toResolvedCallableSymbol()?.callableId ?: return false
        // In K2 a constructor's callable name is the class name, not <init>.
        return call.calleeReference.toResolvedCallableSymbol() is FirConstructorSymbol && id.classId?.asString() == "io/kasp/AspModule"
    }

    /** The name of the member of `AspModule` that [call] calls, if it calls one and resolved without error. */
    private fun member(call: FirQualifiedAccessExpression): String? {
        if (call.calleeReference is FirResolvedErrorReference) return null
        val id = call.calleeReference.toResolvedCallableSymbol()?.callableId ?: return null
        return id.callableName.asString().takeIf { id.classId?.asString() == "io/kasp/AspModule" }
    }

    private companion object {
        const val MAX_DEPTH = 64

        /** A test hook: where to write the schemas of each `input` and `output`; see [Analyzer.dumped]. */
        val DUMP: String? get() = System.getProperty("kasp.check.dumpSchemas")
        val RETURNS_MODULE = setOf("rules", "input", "schema", "source", "selectiveSource", "joiningSource", "lazySource", "facts", "constant")
        val PROPERTIES = setOf("pushDown", "joinValuesLimit", "name", "mapper")
    }
}
