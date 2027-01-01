# Priest · The Liar and dialetheism

Does a sentence denying its own truth have both truth values or neither, and what would let us prove an arbitrary claim?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Liar/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Liar/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Liar/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Liar.lean)

[Transfer to LP and FDE](../../../Docs/Connections.md#the-liar)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The Liar is both true and false](readings/original.json) | Some valuation agrees with every sentence definition and assigns each named sentence truth, falsity or both. In it the Liar is both true and false, and the basic false statement lacks truth. From no assumptions, the calculus cannot derive that false statement without detachment and can derive every formula with detachment. | [`divide`](results/original-divide.json) |
| [The Liar remains undefined](readings/contrast.json) | Some solution gives this name the proposed value if and only if the value gives it both signs or neither. | [`four_valued_liar`](results/contrast-four-valued-liar.json) |

## Alternative assumptions

* [Does banning the literal Curry sentence prevent a chosen false fact from being proved?](readings/alternatives.json)
* [Can a report that the Liar lacks truth be asserted as its own internal negation?](readings/boundary.json)

## Related arguments

Can rational rejection license detachment without allowing the Liar or Curry to establish an arbitrary falsehood?

* [Confuse · Can the chosen conclusion B be proved without assumptions?](readings/exchange-confuse.json)
* [Weak · Does accepting A and m(A,B) permit accepting B?](readings/exchange-weak.json)
* [Local · Every derived claim is supported in each model where the premises are supported.](readings/exchange-local.json)
* [Reason · Can one withhold acceptance of each disjunct while accepting their disjunction?](readings/exchange-reason.json)

## Comparing interpretations

Local material detachment and a valid conclusion from the original premises have different requirements.

Validity here asks whether strict truth of every premise excludes outright falsity of the conclusion in all compatible assignments. Middle conclusions pass. Universal claims about reuse quantify over arguments in the stated language. No means a failure of inference or a counterexample to the rule.

| Case | Claim to test | [Positive support](readings/comparison-positive-support.json) | [Strict preservation](readings/comparison-strict-preservation.json) | [Strict to tolerant](readings/comparison-strict-to-tolerant.json) |
| --- | --- | --- | --- | --- |
| A transparent Liar denies its own truth. | The Liar follows from no premises. | [yes](results/comparison-positive-support-first.json) | [no](results/comparison-strict-preservation-second.json) | [yes](results/comparison-strict-to-tolerant-third.json) |
| Transparent Liar and Curry definitions are available. | A false basic fact follows from no premises. | [no](results/comparison-positive-support-first.json) | [no](results/comparison-strict-preservation-second.json) | [no](results/comparison-strict-to-tolerant-third.json) |
| A and its material implication to B are given. A is an ordinary two-valued fact. | B follows. | [yes](results/comparison-positive-support-first.json) | [yes](results/comparison-strict-preservation-second.json) | [yes](results/comparison-strict-to-tolerant-third.json) |
| A and its material implication to B are premises, with no condition on A. | B follows for all A and B. | [no](results/comparison-positive-support-first.json) | [yes](results/comparison-strict-preservation-second.json) | [yes](results/comparison-strict-to-tolerant-third.json) |
| C says that if C is true, a false basic claim follows. | C is a permissible conclusion from no premises. | [yes](results/comparison-positive-support-first.json) | [no](results/comparison-strict-preservation-second.json) | [yes](results/comparison-strict-to-tolerant-third.json) |
| Use C itself as premise with the same definition. | The false basic claim follows locally. | [no](results/comparison-positive-support-first.json) | [yes](results/comparison-strict-preservation-second.json) | [yes](results/comparison-strict-to-tolerant-third.json) |
| The two individual inferences in a chain are valid by the same standard. The middle sentence is unrestricted. | The combined inference must be valid. | [yes](results/comparison-positive-support-first.json) | [yes](results/comparison-strict-preservation-second.json) | [no](results/comparison-strict-to-tolerant-third.json) |
| The intermediate has only classical values in all models. | The two valid inferences compose. | [yes](results/comparison-positive-support-first.json) | [yes](results/comparison-strict-preservation-second.json) | [yes](results/comparison-strict-to-tolerant-third.json) |

## Revisiting the inference

**Common ground** — The two local inferences must each meet the chosen standard. Test whether all such pairs compose through the specified formula.

**Assumption under review** — Permission to compose in a fixed position must be licensed uniformly across all background positions.

| Case | Claim to test | [Positive support](readings/revision-positive-support.json) | [Strict to tolerant](readings/revision-strict-to-tolerant.json) | [Common background](readings/revision-common-background.json) | [Immediate composition](readings/revision-immediate-composition.json) |
| --- | --- | --- | --- | --- | --- |
| Use C ∨ E with C the false-target Curry sentence, E the self-repeating sentence. The background contains E throughout. Ask for reuse relative to this background even with added premises. | Composition is safe through this intermediate in the given position. | [yes](results/revision-positive-support-inherited.json) | [no](results/revision-strict-to-tolerant-inherited.json) | [yes](results/revision-common-background-single-fact.json) | [yes](results/revision-immediate-composition-no-added.json) |
| Keep C ∨ E and use ¬E as background throughout. E can be strictly false. | Composition is safe through this intermediate in the given position. | [yes](results/revision-positive-support-inherited.json) | [no](results/revision-strict-to-tolerant-inherited.json) | [no](results/revision-common-background-single-fact.json) | [no](results/revision-immediate-composition-no-added.json) |

[Proposed reading](readings/reconsideration.json) — Allow mixed reuse through formulas consistent at each surviving classical setting of E.

A standing affirmation licenses the disjunction where a denial does not. Unrestricted Curry composition still fails.

**Limit** — The local criterion uses two isolable settings in this particular bank. Immediate composition can be vacuous.

**Proofs** — [`inherited`](results/reconsideration-inherited.json) · [`original`](results/reconsideration-original.json)

## Sources

* [David Ripley, Paradoxes and Failures of Cut](../../sources/david-ripley-paradoxes-and-failures-of-cut.json)
* [Graham Priest, In Contradiction, 2nd ed. (2006)](../../sources/graham-priest-in-contradiction-2nd-ed-2006.json)
* [Greg Restall, Assertion, Denial, Accepting, Rejecting, Symmetry, Paradox, and All That, version 0.95 (July 2004)](../../sources/greg-restall-assertion-denial-accepting-rejecting-symmetry-paradox-and-all-that.json)
* [Pablo Cobreros, Paul Égré, David Ripley and Robert van Rooij, Reaching Transparent Truth](../../sources/pablo-cobreros-paul-egre-david-ripley-and-robert-van-rooij-reaching-transparent.json)
* [Saul Kripke, Outline of a Theory of Truth (1975)](../../sources/saul-kripke-outline-of-a-theory-of-truth-1975.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
