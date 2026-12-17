package io.kasp

/**
 * Marks API that is public only so that the `kasp-rdf` module can use it, or for inspecting
 * the push-down: [io.kasp.module.Selection], [io.kasp.module.ArgumentCondition],
 * [AspModule.selectiveSource], [AspModule.selection] and [io.kasp.module.pushable].
 *
 * It is **not stable**: it may change or disappear in any release, including patch releases.
 * Using it takes an opt-in, `@OptIn(KaspInternalApi::class)` or the compiler argument
 * `-opt-in=io.kasp.KaspInternalApi`.
 */
@RequiresOptIn(
    message = "This is internal API of kasp, public only for its modules; it is not stable and may change at any time.",
    level = RequiresOptIn.Level.ERROR,
)
@Retention(AnnotationRetention.BINARY)
@Target(
    AnnotationTarget.CLASS,
    AnnotationTarget.FUNCTION,
    AnnotationTarget.PROPERTY,
    AnnotationTarget.TYPEALIAS,
)
@MustBeDocumented
public annotation class KaspInternalApi
