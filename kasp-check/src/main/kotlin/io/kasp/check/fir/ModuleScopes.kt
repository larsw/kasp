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
import org.jetbrains.kotlin.fir.expressions.FirCatch
import org.jetbrains.kotlin.fir.expressions.FirExpression
import org.jetbrains.kotlin.fir.expressions.FirFunctionCall
import org.jetbrains.kotlin.fir.expressions.FirPropertyAccessExpression
import org.jetbrains.kotlin.fir.expressions.FirQualifiedAccessExpression
import org.jetbrains.kotlin.fir.expressions.FirReturnExpression
import org.jetbrains.kotlin.fir.expressions.FirSpreadArgumentExpression
import org.jetbrains.kotlin.fir.expressions.FirThisReceiverExpression
import org.jetbrains.kotlin.fir.expressions.FirTryExpression
import org.jetbrains.kotlin.fir.expressions.FirVarargArgumentsExpression
import org.jetbrains.kotlin.fir.expressions.FirWhenBranch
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
import org.jetbrains.kotlin.fir.types.isUnit
import org.jetbrains.kotlin.fir.types.resolvedType
import org.jetbrains.kotlin.fir.visitors.FirVisitorVoid
import java.util.IdentityHashMap

/**
 * Finds the module scopes of a compilation ([session]) and what they show (see [ModuleScope]). A scope starts at
 * an `aspModule(...)` call or at `AspModule(...)`; it holds the lambda given to `aspModule` and, if the module is
 * stored in a local `val`, the block of that `val`. Every use of the module there is classified: a call of a member
 * of `AspModule` (texts, declarations, solving, its properties), a statement whose value is not used, a local
 * `val` that holds it too, or else an escape.
 */
@OptIn(SymbolInternals::class)
internal class ModuleScopes(private val session: FirSession) {
    private val classes = FirClasses(session)
    private val model = MappingModel()
    private val parents = IdentityHashMap<FirFile, IdentityHashMap<FirElement, FirElement>>()
    private val analyses = IdentityHashMap<FirFunctionCall, Analysis?>()

    /** A scope with the texts it adds (each with the offset its checks are made at) and its declaration calls. */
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
                (y as? FirFunctionCall)?.takeIf { isAspModule(it) && lambdaOf(it) === lambda }
            }
            is FirPropertyAccessExpression -> {
                if (e.explicitReceiver != null) return null
                val property = (e.calleeReference.toResolvedCallableSymbol() as? FirPropertySymbol)?.fir ?: return null
                if (!property.isLocal || property.isVar || property.delegate != null) return null
                val initializer = property.initializer ?: return null
                originOf(initializer, property, parents, depth + 1)
            }
            is FirFunctionCall -> when {
                isAspModule(e) || isConstructor(e) -> e
                member(e) in RETURNS_MODULE -> originOf(e.dispatchReceiver ?: return null, e, parents, depth + 1)
                else -> null
            }
            else -> null
        }
    }

    private inner class Analyzer(private val origin: FirFunctionCall, private val parents: Map<FirElement, FirElement>) {
        private val lambda: FirAnonymousFunction? = if (isAspModule(origin)) lambdaOf(origin) else null
        private val holder: FirProperty? = (parents[origin] as? FirProperty)?.takeIf { it.initializer === origin && isLocalVal(it) }
        private val holderBlock: FirBlock? = holder?.let { parents[it] as? FirBlock }
        private val mapperDefault = defaultMapper(origin)

        private val receivers: Set<FirBasedSymbol<*>> = listOfNotNull<FirBasedSymbol<*>>(lambda?.symbol, lambda?.receiverParameter?.symbol).toSet()
        private val aliases = HashSet<FirBasedSymbol<*>>()
        private val accesses = HashMap<FirBasedSymbol<*>, MutableList<Pair<FirElement, FirElement>>>()
        private val work = ArrayDeque<Pair<FirElement, FirElement?>>()

        private val declarations = ArrayList<ModuleScope.Declaration>()
        private val calls = IdentityHashMap<FirFunctionCall, ModuleScope.Declaration>()
        private val texts = IdentityHashMap<FirFunctionCall, Int>()
        private val escapes = ArrayList<Int>()
        private val solves = ArrayList<Int>()
        private val returns = ArrayList<Int>()

        fun run(): Analysis {
            if (isAspModule(origin) && lambda == null && blockArgument(origin) != null) escape(origin)
            // The references to the module in the scope, each with the element it is in.
            val region: FirElement = holderBlock ?: origin
            region.accept(object : FirVisitorVoid() {
                private val stack = ArrayList<FirElement>()
                override fun visitElement(element: FirElement) {
                    val parent = stack.lastOrNull()
                    if (parent != null) collect(element, parent)
                    stack += element
                    element.acceptChildren(this)
                    stack.removeAt(stack.size - 1)
                }
            })
            work.addFirst(origin to parents[origin])
            while (work.isNotEmpty()) {
                val (node, parent) = work.removeFirst()
                classify(node, parent)
            }
            val range = lambda?.source?.let { it.startOffset until it.endOffset }
            val scope = ModuleScope(declarations, escapes, solves, returns, range)
            return Analysis(scope, texts, calls)
        }

        private fun collect(element: FirElement, parent: FirElement) {
            when (element) {
                is FirThisReceiverExpression -> if (receivers.any { it == element.calleeReference.boundSymbol }) work += element to parent
                is FirPropertyAccessExpression -> if (element.explicitReceiver == null) {
                    (element.calleeReference.toResolvedCallableSymbol() as? FirPropertySymbol)?.let { s ->
                        if (s.fir.isLocal) accesses.getOrPut(s) { ArrayList() } += element to parent
                    }
                }
                is FirReturnExpression -> if (lambda != null && element.target.labeledElement === lambda && lambda.body?.statements?.lastOrNull() !== element) {
                    returns += element.source?.startOffset ?: 0
                }
                else -> Unit
            }
        }

        /** Where the module that [node] evaluates to goes, [node] being in [parent]. */
        private fun classify(node: FirElement, parent: FirElement?) {
            when {
                parent is FirQualifiedAccessExpression &&
                    (parent.dispatchReceiver === node || parent.extensionReceiver === node || parent.explicitReceiver === node) ->
                    use(parent, node)
                parent is FirBlock -> {
                    if (parent.statements.lastOrNull() !== node || parents[parent] is FirFunction) return
                    work += parent to parents[parent]
                }
                parent is FirReturnExpression && parent.result === node -> {
                    val target = parent.target.labeledElement
                    val discarded = target === lambda || target is FirAnonymousFunction && target.returnTypeRef.coneType.isUnit
                    if (!discarded) escape(node)
                }
                parent is FirProperty && parent.initializer === node && isLocalVal(parent) -> {
                    if (aliases.add(parent.symbol)) accesses[parent.symbol].orEmpty().forEach { work += it }
                }
                parent is FirWhenBranch && parent.result === node -> parents[parent]?.let { w -> work += w to parents[w] }
                parent is FirCatch -> parents[parent]?.let { t -> work += t to parents[t] }
                parent is FirTryExpression -> work += parent to parents[parent]
                else -> escape(node)
            }
        }

        /** [call] has the module [node] as a receiver. */
        private fun use(call: FirQualifiedAccessExpression, node: FirElement) {
            val name = member(call)
            if (name == null || call.dispatchReceiver !== node) return escape(node)
            if (call !is FirFunctionCall) {
                if (name !in PROPERTIES) escape(node)
                return
            }
            val start = call.source?.startOffset ?: 0
            when (name) {
                "rules", "plusAssign", "unaryPlus" -> {
                    val text = if (name == "unaryPlus") call.extensionReceiver else call.argumentList.arguments.firstOrNull()
                    texts[call] = text?.source?.startOffset ?: start
                }
                "input" -> declare(call, ModuleScope.Kind.INPUT, dumped(call, input(call)))
                "output" -> declare(call, ModuleScope.Kind.OUTPUT, dumped(call, output(call)))
                "schema" -> declare(call, ModuleScope.Kind.SCHEMA, schema(call))
                "source", "selectiveSource", "joiningSource", "lazySource" ->
                    declare(call, ModuleScope.Kind.SOURCE, null, argument(call, "predicate")?.let { constantString(it, session) })
                "facts", "constant" -> Unit
                "solve", "program", "first", "selection", "session" -> solves += start
                else -> return escape(node)
            }
            if (name in RETURNS_MODULE) work += call to parents[call]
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

        private fun declare(call: FirFunctionCall, kind: ModuleScope.Kind, registrations: List<Registration>?, predicate: String? = null) {
            val d = ModuleScope.Declaration(
                kind, call.source?.startOffset ?: 0, call.source?.endOffset ?: Int.MAX_VALUE,
                topLevel(call), inLambda(call), registrations, predicate,
            )
            declarations += d
            calls[call] = d
        }

        /** The module that [node] evaluates to escapes: after the call, if [node] is the call that makes or returns it. */
        private fun escape(node: FirElement) {
            escapes += (if (node is FirFunctionCall) node.source?.endOffset else node.source?.startOffset) ?: 0
        }

        /** Whether [call] is a statement of the lambda body or of the block of the `val` that holds the module. */
        private fun topLevel(call: FirFunctionCall): Boolean {
            var x: FirElement = call
            repeat(MAX_DEPTH) {
                val p = parents[x] ?: return false
                when {
                    p is FirBlock -> return (p === lambda?.body || p === holderBlock) && p.statements.any { it === x }
                    p is FirReturnExpression && p.result === x && p.target.labeledElement === lambda -> x = p
                    p is FirProperty && p.initializer === x && p.isLocal -> x = p
                    p is FirFunctionCall && p.dispatchReceiver === x && member(p) in RETURNS_MODULE -> x = p
                    else -> return false
                }
            }
            return false
        }

        private fun inLambda(call: FirFunctionCall): Boolean {
            var x: FirElement? = call
            while (x != null && x !== lambda && x !== holderBlock) x = parents[x]
            return x != null && x === lambda
        }

        /** The schemas an `input` or `output` registers, if the module has the default `Mapper`. */
        private inline fun mapped(block: () -> Mapped<List<Registration>>): Mapped<List<Registration>> =
            if (!mapperDefault) Mapped.Unknown("the module has another Mapper") else block()

        /** The schemas an `input` registers, by its overload: `Iterable<T>`, `Map<K, V>`, `T` or `input(values)`. */
        private fun input(call: FirFunctionCall): Mapped<List<Registration>> {
            val unknown = Mapped.Unknown("the input is not known")
            val function = call.calleeReference.toResolvedCallableSymbol() as? FirFunctionSymbol<*> ?: return unknown
            val parameters = function.valueParameterSymbols.map { it.name.asString() }
            val types = call.typeArguments.map { (it as? FirTypeProjectionWithVariance)?.typeRef?.coneType ?: return unknown }
            fun model(i: Int): TypeModel = classes.type(types.getOrNull(i) ?: return TypeModel.Unknown("no type argument"), inClass = false)
            val values = function.valueParameterSymbols.getOrNull(1)?.resolvedReturnType as? ConeClassLikeType
            return mapped {
                when {
                    parameters == listOf("values", "alias") -> when (val p = model.predicateOf(model(0))) {
                        is Mapped.Known -> model.registrations(p.value, model(0))
                        is Mapped.Fails -> p
                        is Mapped.Unknown -> p
                    }
                    else -> {
                        val predicate = argument(call, "predicate")?.let { constantString(it, session) }
                            ?: return Mapped.Unknown("the predicate is not a constant")
                        when {
                            parameters.getOrNull(1) == "value" -> model.registrations(predicate, model(0))
                            values?.lookupTag?.classId?.asString() == MappingModel.MAP -> model.mapRegistrations(predicate, model(0), model(1))
                            values?.lookupTag?.classId?.asString() == MappingModel.ITERABLE -> model.registrations(predicate, model(0))
                            else -> unknown
                        }
                    }
                }
            }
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

    private fun lambdaOf(call: FirFunctionCall): FirAnonymousFunction? = (blockArgument(call) as? FirAnonymousFunctionExpression)?.anonymousFunction

    /** Whether the module made by [call] has the default `Mapper`: none is given, or `Mapper.Default`. */
    private fun defaultMapper(call: FirFunctionCall): Boolean {
        val mapper = argument(call, "mapper") ?: return true
        val id = (mapper as? FirPropertyAccessExpression)?.calleeReference?.toResolvedCallableSymbol()?.callableId ?: return false
        return id.classId?.asString() == "io/kasp/mapping/Mapper.Companion" && id.callableName.asString() == "Default"
    }

    private fun isLocalVal(p: FirProperty) = p.isLocal && !p.isVar && p.delegate == null

    private fun isAspModule(call: FirFunctionCall): Boolean {
        if (call.calleeReference is FirResolvedErrorReference) return false
        val id = call.calleeReference.toResolvedCallableSymbol()?.callableId ?: return false
        return id.classId == null && id.packageName.asString() == "io.kasp" && id.callableName.asString() == "aspModule"
    }

    private fun isConstructor(call: FirFunctionCall): Boolean {
        if (call.calleeReference is FirResolvedErrorReference) return false
        val id = call.calleeReference.toResolvedCallableSymbol()?.callableId ?: return false
        return id.classId?.asString() == "io/kasp/AspModule" && id.callableName.asString() == "<init>"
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
