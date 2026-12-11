package io.kasp.mapping

/*
 * Mapping annotations, modelled on the JPA annotations JASP relies on (Figure 3 of the paper).
 * The equivalent `jakarta.persistence` / `javax.persistence` annotations are honoured as well
 * (detected by name, so kasp itself has no JPA dependency):
 *
 *   kasp                    JPA
 *   @AspPredicate("p")      @Table(name = "p"), @Entity(name = "p")
 *   @AspId                  @Id, @EmbeddedId
 *   @AspColumn("c")         @Column(name = "c")
 *   @AspTransient           @Transient
 *   @AspAssociation("p")    @OneToMany / @ManyToMany / @ElementCollection with @JoinTable(name = "p")
 *                           or @CollectionTable(name = "p")
 */

/** Predicate name for a class (default: the simple class name with a lower-case first letter). */
@Target(AnnotationTarget.CLASS)
@Retention(AnnotationRetention.RUNTIME)
public annotation class AspPredicate(val name: String)

/**
 * Marks the identifier (key) of an entity. Entities are referenced from other objects by
 * their key, and may own associations ([AspAssociation]).
 */
@Target(AnnotationTarget.VALUE_PARAMETER, AnnotationTarget.PROPERTY, AnnotationTarget.FIELD)
@Retention(AnnotationRetention.RUNTIME)
public annotation class AspId

/** Overrides the column name used by named (non-positional) notation. */
@Target(AnnotationTarget.VALUE_PARAMETER, AnnotationTarget.PROPERTY, AnnotationTarget.FIELD)
@Retention(AnnotationRetention.RUNTIME)
public annotation class AspColumn(val name: String)

/** Excludes a property from the mapping (it must have a default value to be read back). */
@Target(AnnotationTarget.VALUE_PARAMETER, AnnotationTarget.PROPERTY, AnnotationTarget.FIELD)
@Retention(AnnotationRetention.RUNTIME)
public annotation class AspTransient

/**
 * Maps a collection- or map-valued property of an entity to an associative predicate
 * `predicate(ownerKey..., element...)` (for maps: `predicate(ownerKey..., key..., value...)`).
 * The default predicate name is the property name.
 */
@Target(AnnotationTarget.VALUE_PARAMETER, AnnotationTarget.PROPERTY, AnnotationTarget.FIELD)
@Retention(AnnotationRetention.RUNTIME)
public annotation class AspAssociation(val predicate: String = "")
