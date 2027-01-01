# Spinoza · Substance monism

What does the proof of a single substance need from divine infinity beyond an infinite number of attributes?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/SubstanceMonism/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/SubstanceMonism/Readings.lean) · [Comparison](../../../Philosophy/Arguments/SubstanceMonism/Comparison.lean) · [Revision](../../../Philosophy/Arguments/SubstanceMonism.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Absolute infinity](readings/original.json) | The target is that g is the sole substance in the actual scenario and every conceived candidate equals g. The selected commitments guarantee this for every model and choice of actual scenario if and only if all five are selected. | [`exact_dependencies`](results/original-exact-dependencies.json) |
| [Infinity as number](readings/contrast.json) | Both substances exist necessarily, so every conceivable substance is realized. Each has infinitely many attributes and lacks some. Each is conceived through itself alone. Sharing an attribute implies identity and hence conception through one another. With every substance eligible, each shares an attribute with an eligible substance, yet neither is the sole substance. | [`infinite_blocks`](results/contrast-infinite-blocks.json) |

## Alternative assumptions

* [Can maximality replace possession of every attribute?](readings/alternatives.json)
* [Can nonsharing exclude a conceived rival that never coexists with God?](readings/boundary.json)

## Related arguments

Can a true idea of substance be satisfied by something other than its purported subject?

* [Scholium · Every admitted candidate is matched by an existing substance.](readings/exchange-scholium.json)
* [Affirm · God alone exists as substance here and every admitted substance candidate equals God.](readings/exchange-affirm.json)
* [Profile · God alone exists as substance here and every admitted substance candidate equals God.](readings/exchange-profile.json)
* [Subject · God alone exists as substance here and every admitted substance candidate equals God.](readings/exchange-subject.json)
* [Persist · Every admitted substance exists at every index.](readings/exchange-persist.json)

## Comparing interpretations

When can one exclude two distinct substances on the basis of the attributes through which they are conceived?

Test the argument for I.5 and its application in a single setting. Say yes if two distinct substances answering to the descriptions are ruled out. A case proposing two distinct bearers is a challenge to be tested. Equal attribute profiles cannot be distinguished by modes alone. Conceiving an attribute through itself leaves open whether it singles out its bearer. Add that last premise explicitly where stated. All listed profiles are complete unless marked partial. Consider only the stated moves. Reading I.2 itself as forbidding overlap across different profiles would strengthen these premises.

| Case | Claim to test | [Whole profile](readings/comparison-whole-profile.json) | [Every attribute](readings/comparison-every-attribute.json) | [Affirmative description](readings/comparison-affirmative-description.json) |
| --- | --- | --- | --- | --- |
| Both profiles contain exactly c and d. | Distinct substances are excluded. | [yes](results/comparison-whole-profile-profiles.json) | [yes](results/comparison-every-attribute-essence.json) | [yes](results/comparison-affirmative-description-one-each.json) |
| Both profiles contain c alone. Alleged differences concern their modes. | A difference solely of modes cannot ground two substances. | [yes](results/comparison-whole-profile-profiles.json) | [yes](results/comparison-every-attribute-essence.json) | [yes](results/comparison-affirmative-description-one-each.json) |
| One has c alone. The other has d alone. | The argument already rules this pair out. | [no](results/comparison-whole-profile-profiles.json) | [no](results/comparison-every-attribute-essence.json) | [no](results/comparison-affirmative-description-one-each.json) |
| One has c and d. The other has d and e. Each attribute can be grasped independently of the others. | Their distinction is excluded. | [no](results/comparison-whole-profile-profiles.json) | [yes](results/comparison-every-attribute-essence.json) | [no](results/comparison-affirmative-description-one-each.json) |
| Leibniz's c,d and d,e profiles. Grasping d alone must suffice to identify each particular bearer of d. | Distinct substances are excluded. | [yes](results/comparison-whole-profile-profiles.json) | [yes](results/comparison-every-attribute-essence.json) | [yes](results/comparison-affirmative-description-one-each.json) |
| One substance has every attribute, modeled by c,d,e. Another proposal has c alone. Grant only prior individuation by full profiles. | The rival is excluded. | [no](results/comparison-whole-profile-profiles.json) | [yes](results/comparison-every-attribute-essence.json) | [yes](results/comparison-affirmative-description-one-each.json) |
| As in subset but now grant I.5 in its stated strong use, excluding any shared attribute across distinct substances. | The rival is excluded. | [yes](results/comparison-whole-profile-profiles.json) | [yes](results/comparison-every-attribute-essence.json) | [yes](results/comparison-affirmative-description-one-each.json) |
| Both are described as having c. Either might also have d. The descriptions leave that open. | The two descriptions already exclude distinct substances. | [no](results/comparison-whole-profile-profiles.json) | [yes](results/comparison-every-attribute-essence.json) | [yes](results/comparison-affirmative-description-one-each.json) |
| Only c is mentioned for the first, and only d for the second. Other attributes are left open, with each attribute sufficient to identify its own bearer. | Different attributes under consideration suffice to exclude distinct substances. | [no](results/comparison-whole-profile-profiles.json) | [no](results/comparison-every-attribute-essence.json) | [no](results/comparison-affirmative-description-one-each.json) |

## Revisiting the inference

**Common ground** — An affirmative description must be true of its intended bearer and of no other admitted bearer. Conjunctions of genuine attributes are allowed.

**Assumption under review** — A particular mind can use every attribute true of the bearer in its description.

| Case | Claim to test | [Any positive description](readings/revision-any-positive-description.json) | [A private mark](readings/revision-a-private-mark.json) | [What this mind can grasp](readings/revision-what-this-mind-can-grasp.json) | [A substantive description](readings/revision-a-substantive-description.json) |
| --- | --- | --- | --- | --- | --- |
| Three proposed profiles are cd, ce and de. The inquirer can use c and d and seeks to single out the bearer of cd. | This inquirer has a positive description that singles out the intended bearer. | [yes](results/revision-any-positive-description-unlimited.json) | [no](results/revision-a-private-mark-no-private.json) | [yes](results/revision-what-this-mind-can-grasp-two-marks.json) | [yes](results/revision-a-substantive-description-separate.json) |
| Keep the same profiles and available attributes. The inquirer seeks to single out the bearer of ce. | This inquirer has a positive description that singles out the intended bearer. | [yes](results/revision-any-positive-description-unlimited.json) | [no](results/revision-a-private-mark-no-private.json) | [no](results/revision-what-this-mind-can-grasp-two-marks.json) | [no](results/revision-a-substantive-description-separate.json) |

[Proposed reading](readings/reconsideration.json) — Identifying a bearer affirmatively for this inquirer requires that one mind can use the identifying marks together. A nonempty description also requires some accessible mark of that bearer.

Knowing c and d suffices for cd among these three candidates. The same two marks cannot positively pick out ce. Restricted access concerns the epistemic application and leaves the ontological conditional intact.

**Limit** — Conjoining indefinitely many accessible marks remains a formal idealization. The example concerns candidate descriptions, with no claim that several substances in the model are compatible with Spinoza’s metaphysics.

**Proofs** — [`price`](results/reconsideration-price.json) · [`full_price`](results/reconsideration-full-price.json)

## Sources

* [Baruch Spinoza and E. W. von Tschirnhaus, correspondence, adapted by Jonathan Bennett](../../sources/baruch-spinoza-and-e-w-von-tschirnhaus-correspondence-adapted-by-jonathan-bennett.json)
* [Baruch Spinoza, Ethics, 1677, trans. R. H. M. Elwes](../../sources/baruch-spinoza-ethics-1677-trans-r-h-m-elwes.json)
* [Baruch Spinoza, Ethics, 1677](../../sources/baruch-spinoza-ethics-1677.json)
* [G. W. Leibniz, remarks on Spinoza’s Ethics, trans. G. M. Duncan, 1908](../../sources/g-w-leibniz-remarks-on-spinozas-ethics-trans-g-m-duncan-1908.json)
* [Michael Della Rocca, Explaining Explanation and the Multiplicity of Attributes](../../sources/michael-della-rocca-explaining-explanation-and-the-multiplicity-of-attributes.json)
* [Ruben Noorloos, ‘Except God, no substance can be conceived’: Spinoza on Other Substances](../../sources/ruben-noorloos-except-god-no-substance-can-be-conceived-spinoza-on-other-substances.json)
* [Samuel Newlands, Spinoza’s Modal Metaphysics, Stanford Encyclopedia of Philosophy](../../sources/samuel-newlands-spinozas-modal-metaphysics-stanford-encyclopedia-of-philosophy.json)
* [Taylor-Grey Miller, Spinoza’s Monism: A Critique of the Guéroult-Loeb Interpretation, 2015](../../sources/taylor-grey-miller-spinozas-monism-a-critique-of-the-gueroult-loeb-interpretation.json)
* [Valtteri Viljanen, Spinoza’s Ontology, in The Cambridge Companion to Spinoza’s Ethics](../../sources/valtteri-viljanen-spinozas-ontology-in-the-cambridge-companion-to-spinozas-ethics.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
