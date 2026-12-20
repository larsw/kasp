package io.kasp.ground

import io.kasp.syntax.ArithOp
import io.kasp.syntax.Term
import io.kasp.syntax.cartesian
import io.kasp.syntax.evaluate
import io.kasp.syntax.hasInterval
import io.kasp.syntax.isGround
import io.kasp.syntax.variables
import io.kasp.util.IntList

// Terms of a rule compiled against the slots of its variables. The grounder numbers the variables
// of each rule and keeps a binding in an array indexed by slot (null while unbound), so evaluating
// a term needs no map lookups and integer arithmetic needs no allocation.

/**
 * The value (a [Term]) of each variable of a rule, by slot; `null` while the variable is unbound.
 * An array of `Any?` rather than of `Term?`: the JVM checks every store into an array whose
 * element type is an interface, which costs more than the rest of a match.
 */
internal typealias Bindings = Array<Any?>

/** Returned by [Ev.num] when the fast integer path does not apply. */
internal const val NO_NUM: Long = Long.MIN_VALUE

/** A compiled term: [eval] substitutes the bindings and evaluates arithmetic like [Term.evaluate]. */
internal abstract class Ev {
    abstract fun eval(b: Bindings): Term?

    /**
     * The integer [eval] would return, without allocating. [NO_NUM] means "not known to be an
     * integer": the value is undefined, not an integer, or happens to be [NO_NUM]; ask [eval] then.
     */
    open fun num(b: Bindings): Long {
        val t = eval(b)
        return if (t is Term.Num) t.value else NO_NUM
    }
}

/** A term without variables, evaluated once. */
private class ConstEv(private val value: Term?) : Ev() {
    private val number = (value as? Term.Num)?.value ?: NO_NUM

    override fun eval(b: Bindings): Term? = value
    override fun num(b: Bindings): Long = number
}

private class SlotEv(private val slot: Int) : Ev() {
    override fun eval(b: Bindings): Term? = b[slot] as Term?
    override fun num(b: Bindings): Long {
        val t = b[slot]
        return if (t is Term.Num) t.value else NO_NUM
    }
}

private class FnEv(private val name: String, private val args: Array<Ev>) : Ev() {
    override fun eval(b: Bindings): Term? {
        val out = ArrayList<Term>(args.size)
        for (a in args) out += a.eval(b) ?: return null
        return Term.Fn(name, out)
    }

    override fun num(b: Bindings): Long = NO_NUM
}

/**
 * Binary integer arithmetic. There is a class per operator, each with its own copy of [operands],
 * so that the JIT compiler profiles the operand types of each operator separately.
 */
private sealed class ArithEv(private val op: ArithOp, private val left: Ev, private val right: Ev) : Ev() {
    /** [f] applied to the integer values of the operands, or [NO_NUM] if one has none. */
    protected inline fun operands(b: Bindings, f: (Long, Long) -> Long): Long {
        val x = left.num(b)
        if (x == NO_NUM) return NO_NUM
        val y = right.num(b)
        if (y == NO_NUM) return NO_NUM
        return f(x, y)
    }

    override fun eval(b: Bindings): Term? {
        val v = num(b)
        if (v != NO_NUM) return Term.Num(v)
        // Undefined, or an operand or result that is NO_NUM itself: evaluate exactly.
        val x = left.eval(b) as? Term.Num ?: return null
        val y = right.eval(b) as? Term.Num ?: return null
        return op.apply(x.value, y.value)?.let(Term::Num)
    }

    companion object {
        fun of(op: ArithOp, left: Ev, right: Ev): ArithEv = when (op) {
            ArithOp.PLUS -> PlusEv(left, right)
            ArithOp.MINUS -> DifferenceEv(left, right)
            ArithOp.TIMES -> TimesEv(left, right)
            ArithOp.DIV -> DivEv(left, right)
            ArithOp.MOD -> ModEv(left, right)
            ArithOp.POW -> PowEv(left, right)
        }
    }
}

private class PlusEv(left: Ev, right: Ev) : ArithEv(ArithOp.PLUS, left, right) {
    override fun num(b: Bindings): Long = operands(b) { x, y -> x + y }
}

private class DifferenceEv(left: Ev, right: Ev) : ArithEv(ArithOp.MINUS, left, right) {
    override fun num(b: Bindings): Long = operands(b) { x, y -> x - y }
}

private class TimesEv(left: Ev, right: Ev) : ArithEv(ArithOp.TIMES, left, right) {
    override fun num(b: Bindings): Long = operands(b) { x, y -> x * y }
}

private class DivEv(left: Ev, right: Ev) : ArithEv(ArithOp.DIV, left, right) {
    override fun num(b: Bindings): Long = operands(b) { x, y -> if (y == 0L) NO_NUM else x / y }
}

private class ModEv(left: Ev, right: Ev) : ArithEv(ArithOp.MOD, left, right) {
    override fun num(b: Bindings): Long = operands(b) { x, y -> if (y == 0L) NO_NUM else x % y }
}

private class PowEv(left: Ev, right: Ev) : ArithEv(ArithOp.POW, left, right) {
    override fun num(b: Bindings): Long = operands(b) { x, y -> ArithOp.POW.apply(x, y) ?: NO_NUM }
}

private class MinusEv(private val arg: Ev) : Ev() {
    override fun num(b: Bindings): Long {
        val x = arg.num(b)
        return if (x == NO_NUM) NO_NUM else -x
    }

    override fun eval(b: Bindings): Term? {
        val v = num(b)
        if (v != NO_NUM) return Term.Num(v)
        val x = arg.eval(b) as? Term.Num ?: return null
        return Term.Num(-x.value)
    }
}

private class AbsEv(private val arg: Ev) : Ev() {
    override fun num(b: Bindings): Long {
        val x = arg.num(b)
        return if (x == NO_NUM) NO_NUM else kotlin.math.abs(x)
    }

    override fun eval(b: Bindings): Term? {
        val v = num(b)
        if (v != NO_NUM) return Term.Num(v)
        val x = arg.eval(b) as? Term.Num ?: return null
        return Term.Num(kotlin.math.abs(x.value))
    }
}

internal fun Term.compile(slot: (String) -> Int): Ev =
    if (variables().isEmpty()) {
        ConstEv(evaluate(emptyMap()))
    } else {
        when (this) {
            is Term.Var -> SlotEv(slot(name))
            is Term.Fn -> FnEv(name, Array(args.size) { args[it].compile(slot) })
            is Term.BinOp -> ArithEv.of(op, left.compile(slot), right.compile(slot))
            is Term.Minus -> MinusEv(arg.compile(slot))
            is Term.Abs -> AbsEv(arg.compile(slot))
            is Term.Interval -> ConstEv(null)
            else -> ConstEv(evaluate(emptyMap()))
        }
    }

// ---- intervals ---------------------------------------------------------------------------------

/**
 * A compiled term with intervals: [expand] gives its values, intervals expanded as a cartesian
 * product (in order); combinations whose arithmetic is undefined are dropped.
 */
internal abstract class Ex {
    abstract fun expand(b: Bindings): List<Term>

    /** The number of values that [expand] gives, or more (some may be equal, or undefined). */
    abstract fun count(b: Bindings): Long

    /** Whether [value] is one of the values. */
    open fun contains(value: Term, b: Bindings): Boolean = value in expand(b)

    /** Whether this term and [other] have a value in common. */
    fun meets(other: Ex, b: Bindings): Boolean = when {
        this is SingleEx -> expand(b).any { other.contains(it, b) }
        other is SingleEx -> other.meets(this, b)
        else -> other.expand(b).toSet().let { values -> expand(b).any { it in values } }
    }
}

/** The number of values of the interval `lo..hi`. */
private fun size(lo: Term?, hi: Term?): Long = when {
    lo !is Term.Num || hi !is Term.Num || lo.value > hi.value -> 0L
    else -> (hi.value - lo.value + 1).let { if (it > 0) it else Long.MAX_VALUE }
}

/** Sum and product of numbers that are not negative, at most [Long.MAX_VALUE]. */
internal fun saturatedSum(a: Long, b: Long): Long = (a + b).let { if (it < 0) Long.MAX_VALUE else it }

internal fun saturatedProduct(a: Long, b: Long): Long = if (a != 0L && b > Long.MAX_VALUE / a) Long.MAX_VALUE else a * b

private class SingleEx(private val ev: Ev) : Ex() {
    override fun expand(b: Bindings): List<Term> = listOfNotNull(ev.eval(b))

    override fun count(b: Bindings): Long = 1
}

private class IntervalEx(private val from: Ev, private val to: Ev) : Ex() {
    override fun expand(b: Bindings): List<Term> {
        val lo = from.eval(b) as? Term.Num
        val hi = to.eval(b) as? Term.Num
        return if (lo == null || hi == null) emptyList() else (lo.value..hi.value).map(Term::Num)
    }

    override fun contains(value: Term, b: Bindings): Boolean {
        val lo = from.eval(b) as? Term.Num
        val hi = to.eval(b) as? Term.Num
        return value is Term.Num && lo != null && hi != null && value.value in lo.value..hi.value
    }

    override fun count(b: Bindings): Long = size(from.eval(b), to.eval(b))
}

/** An interval whose bounds have intervals: `1..(2..3)` has the values of `1..2` and `1..3`. */
private class NestedIntervalEx(private val from: Ex, private val to: Ex) : Ex() {
    override fun expand(b: Bindings): List<Term> {
        val his = to.expand(b)
        return from.expand(b).flatMap { lo ->
            his.flatMap { hi -> if (lo is Term.Num && hi is Term.Num) (lo.value..hi.value).map(Term::Num) else emptyList() }
        }.distinct()
    }

    override fun count(b: Bindings): Long {
        val his = to.expand(b)
        return from.expand(b).fold(0L) { n, lo -> his.fold(n) { m, hi -> saturatedSum(m, size(lo, hi)) } }
    }
}

private class FnEx(private val name: String, private val args: List<Ex>) : Ex() {
    override fun expand(b: Bindings): List<Term> = cartesian(args.map { it.expand(b) }).map { Term.Fn(name, it) }

    override fun count(b: Bindings): Long = args.fold(1L) { n, a -> saturatedProduct(n, a.count(b)) }
}

private class ArithEx(private val op: ArithOp, private val left: Ex, private val right: Ex) : Ex() {
    override fun expand(b: Bindings): List<Term> {
        val ls = left.expand(b)
        val rs = right.expand(b)
        return ls.flatMap { l ->
            rs.mapNotNull { r -> if (l is Term.Num && r is Term.Num) op.apply(l.value, r.value)?.let(Term::Num) else null }
        }
    }

    override fun count(b: Bindings): Long = saturatedProduct(left.count(b), right.count(b))
}

private class MinusEx(private val arg: Ex) : Ex() {
    override fun expand(b: Bindings): List<Term> = arg.expand(b).mapNotNull { (it as? Term.Num)?.let { n -> Term.Num(-n.value) } }

    override fun count(b: Bindings): Long = arg.count(b)
}

private class AbsEx(private val arg: Ex) : Ex() {
    override fun expand(b: Bindings): List<Term> =
        arg.expand(b).mapNotNull { (it as? Term.Num)?.let { n -> Term.Num(kotlin.math.abs(n.value)) } }

    override fun count(b: Bindings): Long = arg.count(b)
}

internal fun Term.compileExpansion(slot: (String) -> Int): Ex =
    if (!hasInterval()) {
        SingleEx(compile(slot))
    } else {
        when (this) {
            is Term.Interval ->
                if (from.hasInterval() || to.hasInterval()) NestedIntervalEx(from.compileExpansion(slot), to.compileExpansion(slot))
                else IntervalEx(from.compile(slot), to.compile(slot))
            is Term.Fn -> FnEx(name, args.map { it.compileExpansion(slot) })
            is Term.BinOp -> ArithEx(op, left.compileExpansion(slot), right.compileExpansion(slot))
            is Term.Minus -> MinusEx(arg.compileExpansion(slot))
            is Term.Abs -> AbsEx(arg.compileExpansion(slot))
            else -> SingleEx(compile(slot))
        }
    }

// ---- matching ------------------------------------------------------------------------------------

/**
 * A compiled argument pattern: [unify] matches a ground term [g], binding unbound variables and
 * recording their slots on [trail] so that the caller can undo them.
 */
internal abstract class Pat {
    abstract fun unify(g: Any, b: Bindings, trail: IntList): Boolean
}

private class VarPat(private val slot: Int) : Pat() {
    override fun unify(g: Any, b: Bindings, trail: IntList): Boolean {
        val cur = b[slot]
        if (cur == null) {
            b[slot] = g
            trail.add(slot)
            return true
        }
        return cur == g
    }
}

private class ConstPat(private val value: Term) : Pat() {
    override fun unify(g: Any, b: Bindings, trail: IntList): Boolean = value == g
}

private class FnPat(private val name: String, private val args: Array<Pat>) : Pat() {
    override fun unify(g: Any, b: Bindings, trail: IntList): Boolean {
        if (g !is Term.Fn || g.name != name || g.args.size != args.size) return false
        for (i in args.indices) if (!args[i].unify(g.args[i], b, trail)) return false
        return true
    }
}

private class EvalPat(private val ev: Ev) : Pat() {
    override fun unify(g: Any, b: Bindings, trail: IntList): Boolean = ev.eval(b) == g
}

internal fun Term.compilePattern(slot: (String) -> Int): Pat = when (this) {
    is Term.Var -> VarPat(slot(name))
    is Term.Fn -> if (isGround) ConstPat(this) else FnPat(name, Array(args.size) { args[it].compilePattern(slot) })
    is Term.BinOp, is Term.Minus, is Term.Abs -> EvalPat(compile(slot))
    else -> ConstPat(this)
}
