# Leibniz and Black · Identity of indiscernibles

Can distance show that there are two spheres even if no description singles either one out?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Indiscernibles/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Indiscernibles/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Indiscernibles/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Indiscernibles.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The same descriptions apply to each](readings/original.json) | Every formula has the same truth value when all its free variables refer to the first sphere as when they all refer to the second. Agreement on all such tests therefore does not imply identity in this model. | [`black`](results/original-black.json) |
| [Weak discernibility by distance](readings/contrast.json) | If replacing one sphere by another in a single variable preserves every formula under every assignment, the spheres are identical. The spheres still agree on all formulas when every free variable points to the same sphere. A symmetric relation holds between them that holds of neither sphere to itself. | [`relational_repair`](results/contrast-relational-repair.json) |

## Alternative assumptions

* [Does agreement on every unary description require a swap fixing every other object?](readings/alternatives.json)
* [Can a relation distinguish a pair even when every primitive distance test misses it?](readings/boundary.json)

## Related arguments

Can an anonymous report of arriving at iron after travelling two miles establish a second sphere?

* [Traveller · Determine what changes if a two-mile path leads back to its origin.](readings/exchange-traveller.json)
* [Separate · Can two objects agree in unary descriptions yet be distinguished by the relation?](readings/exchange-separate.json)
* [Reported · Can two objects agree in unary descriptions yet be distinguished by the relation?](readings/exchange-reported.json)
* [Distance · Do the endpoints differ under the minimum test?](readings/exchange-distance.json)
* [Filter · Can a defined test distinguish a pair despite loops elsewhere?](readings/exchange-filter.json)

## Comparing interpretations

A witness favoring a sphere need not underwrite any anonymous description that holds of just that sphere.

A description has one object position, no names or parameters, and no identity sign unless stated. Success requires a formula true of one sphere and false of the other in that model. Observers and spheres have distinct types. In the observer examples the only differences allowed beyond those types are the stipulated sight relations and any marks mentioned. No indicates failure to establish such a distinction.

| Case | Claim to test | [Fixed witness](readings/comparison-fixed-witness.json) | [No symmetry](readings/comparison-no-symmetry.json) | [Description in the specified language](readings/comparison-description-in-the-specified-language.json) |
| --- | --- | --- | --- | --- |
| The two iron spheres occupy Black’s symmetric world. | Their distance distinguishes the spheres by a description of one. | [yes](results/comparison-fixed-witness-first.json) | [no](results/comparison-no-symmetry-second.json) | [no](results/comparison-description-in-the-specified-language-third.json) |
| Only by adding a new observer could we say one sphere is on the observer’s left. | The observer supplies a distinction in the original world. | [no](results/comparison-fixed-witness-first.json) | [no](results/comparison-no-symmetry-second.json) | [no](results/comparison-description-in-the-specified-language-third.json) |
| One actual observer sees just one of the spheres. | The spheres can be distinguished. | [yes](results/comparison-fixed-witness-first.json) | [yes](results/comparison-no-symmetry-second.json) | [yes](results/comparison-description-in-the-specified-language-third.json) |
| One observer sees only the first sphere and a matching observer only the second. | The spheres can be distinguished. | [yes](results/comparison-fixed-witness-first.json) | [no](results/comparison-no-symmetry-second.json) | [no](results/comparison-description-in-the-specified-language-third.json) |
| Two matching observers see only the first sphere, a third otherwise matching observer only the second. | The spheres can be distinguished. | [yes](results/comparison-fixed-witness-first.json) | [yes](results/comparison-no-symmetry-second.json) | [no](results/comparison-description-in-the-specified-language-third.json) |
| As in copies with explicit identity comparisons admitted. | The spheres can be distinguished. | [yes](results/comparison-fixed-witness-first.json) | [yes](results/comparison-no-symmetry-second.json) | [yes](results/comparison-description-in-the-specified-language-third.json) |
| As in twins, but only the observer of the first sphere bears a distinctive mark. | The spheres can be distinguished. | [yes](results/comparison-fixed-witness-first.json) | [yes](results/comparison-no-symmetry-second.json) | [yes](results/comparison-description-in-the-specified-language-third.json) |
| In a finite model some witness favors one sphere by a definable relation without names. Every witness agreeing with it on all unary descriptions does so in the same direction. | There is a description holding of one sphere alone. | [yes](results/comparison-fixed-witness-first.json) | [yes](results/comparison-no-symmetry-second.json) | [yes](results/comparison-description-in-the-specified-language-third.json) |

## Revisiting the inference

**Common ground** — Use a finite formula with one object position. The witnesses are actual objects. Equality and names are absent.

**Assumption under review** — The domain is finite, so distinguishing a witness from each opponent separately always permits one description ruling them all out.

| Case | Claim to test | [Fixed witness](readings/revision-fixed-witness.json) | [Description](readings/revision-description.json) | [Uniform comparison](readings/revision-uniform-comparison.json) | [No symmetry](readings/revision-no-symmetry.json) |
| --- | --- | --- | --- | --- | --- |
| Only Castor and Pollux see anything. Both see the same finite chain starts. Only Castor sees an additional infinite chain start. There are no other sight edges. | A finite unary description distinguishes Castor from Pollux. | [yes](results/revision-fixed-witness-shared.json) | [yes](results/revision-description-shared.json) | [yes](results/revision-uniform-comparison-source.json) | [yes](results/revision-no-symmetry-source.json) |
| Each sees separate copies of every finite initial segment of a sequence of marks. Castor alone sees one further object carrying every mark. Only sight, the marks and role distinctions are available. | A finite unary description distinguishes Castor from Pollux. | [yes](results/revision-fixed-witness-private-witness.json) | [no](results/revision-description-private-case.json) | [yes](results/revision-uniform-comparison-all-marks.json) | [yes](results/revision-no-symmetry-all-marks.json) |

[Proposed reading](readings/reconsideration.json) — Keep the finite formula requirement and restrict the equivalence with uniform witnesses to its proved scope.

A single description works in the published sight pattern. Separate finite approximations recover the intended failure even with equality.

**Limit** — The alternative examples use countably many unary tests. The result about the source is conditional on the specified directions and completeness of its sight edges.

**Proofs** — [`source`](results/reconsideration-source.json) · [`panel`](results/reconsideration-panel.json)

## Sources

* [F. A. Muller, The Rise of Relationals](../../sources/f-a-muller-the-rise-of-relationals.json)
* [G. W. Leibniz, Fourth Paper to Clarke](../../sources/g-w-leibniz-fourth-paper-to-clarke.json)
* [Ian Hacking, The Identity of Indiscernibles (1975)](../../sources/ian-hacking-the-identity-of-indiscernibles-1975.json)
* [Max Black, The Identity of Indiscernibles (1952)](../../sources/max-black-the-identity-of-indiscernibles-1952.json)
* [Robert Merrihew Adams, Primitive Thisness and Primitive Identity](../../sources/robert-merrihew-adams-primitive-thisness-and-primitive-identity.json)
* [Simon Saunders, Indistinguishability, The Oxford Handbook of Philosophy of Physics](../../sources/simon-saunders-indistinguishability-the-oxford-handbook-of-philosophy-of-physics.json)
* [Tomasz Bigaj, On Discernibility and Symmetries](../../sources/tomasz-bigaj-on-discernibility-and-symmetries.json)
* [Øystein Linnebo and F. A. Muller, On Witness-Discernibility of Elementary Particles](../../sources/ystein-linnebo-and-f-a-muller-on-witness-discernibility-of-elementary-particles.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
