# Aquinas · The Second Way

If removing a cause disables its effect, must every active chain of causes have a first member?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/SecondWay/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/SecondWay/Readings.lean) · [Comparison](../../../Philosophy/Arguments/SecondWay/Comparison.lean) · [Revision](../../../Philosophy/Arguments/SecondWay.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Dependence requires a source](readings/original.json) | Some active item has no cause, directly causes at least one item and has a route to b. | [`first_for_effect`](results/original-first-for-effect.json) |
| [Removal and regress come apart](readings/contrast.json) | This dependence relation has no cycles and is transitive. Zero requires one. Taking every item to be active meets the rule that each active effect has all its causes active. There is no first cause and no item is grounded. | [`endless`](results/contrast-endless.json) |

## Alternative assumptions

* [Can a series without a source pass every single-cause removal test?](readings/alternatives.json)
* [Can a beginningless succession still contain a first cause of the present effect?](readings/boundary.json)

## Related arguments

When several causes produce one observed effect, does the unity of their government establish one first efficient cause?

* [Policy · One director over productive agents.](readings/exchange-policy.json)
* [Ordinary · At least one first reaches b. Does uniqueness follow?](readings/exchange-ordinary.json)
* [Joined · Exactly one first reaches b and it operates.](readings/exchange-joined.json)
* [All · Exactly one productive first in the graph.](readings/exchange-all.json)
* [Principal · The governor is the unique first. Is b thereby grounded?](readings/exchange-principal.json)

## Comparing interpretations

Does the dependence in the stated order license inferring that the specified effect must fail?

Say yes only if loss follows. The actual production is the exercise of the given ordering of causes. A result can be obtained in any of the available ways. Removal disables exactly the specified contributors. Each listed way requires its contributors and all listed ways are available before removal. Treat the list as complete. The endless case tests what follows without any additional demand for a first source.

| Case | Claim to test | [Existing order](readings/comparison-existing-order.json) | [Result](readings/comparison-result.json) | [Specified contribution](readings/comparison-specified-contribution.json) |
| --- | --- | --- | --- | --- |
| Only a craftsman using a sharp axe can make the cut. Take away the craftsman. | The cut is lost. | [yes](results/comparison-existing-order-present.json) | [yes](results/comparison-result-result.json) | [yes](results/comparison-specified-contribution-revised.json) |
| A craftsman actually cuts with axe A. Axe B could substitute. Take away A. | The actual act of cutting in that order is lost. | [yes](results/comparison-existing-order-present.json) | [no](results/comparison-result-result.json) | [yes](results/comparison-specified-contribution-revised.json) |
| Same alternatives and removal as spare. | The cut as a result is lost. | [yes](results/comparison-existing-order-present.json) | [no](results/comparison-result-result.json) | [no](results/comparison-specified-contribution-revised.json) |
| Both axes are available to the same craftsman and require that agent. Take away the craftsman. | The cut as a result is lost. | [yes](results/comparison-existing-order-present.json) | [yes](results/comparison-result-result.json) | [yes](results/comparison-specified-contribution-revised.json) |
| A is actually used and B is a reserve. Take away B alone. | The actual production is lost. | [no](results/comparison-existing-order-present.json) | [no](results/comparison-result-result.json) | [no](results/comparison-specified-contribution-revised.json) |
| The first cause works through a secondary cause, but could produce the outcome directly. Remove the secondary cause. | The actual production in that order is lost. | [yes](results/comparison-existing-order-present.json) | [no](results/comparison-result-result.json) | [yes](results/comparison-specified-contribution-revised.json) |
| Same as direct. | The outcome is thereby impossible. | [yes](results/comparison-existing-order-present.json) | [no](results/comparison-result-result.json) | [no](results/comparison-specified-contribution-revised.json) |
| Same two possibilities. Consider withholding first causality throughout. | The outcome is lost. | [yes](results/comparison-existing-order-present.json) | [yes](results/comparison-result-result.json) | [yes](results/comparison-specified-contribution-revised.json) |
| Every cause has a further indispensable predecessor. Suppose no first cause, with no further restriction on such series. | The removal rule alone rules out a present effect. | [no](results/comparison-existing-order-infinite.json) | [no](results/comparison-result-infinite.json) | [no](results/comparison-specified-contribution-infinite.json) |

## Revisiting the inference

**Common ground** — Each admissible way to sustain the specified effect must fail before removal establishes its loss.

**Assumption under review** — Every contributor required to produce the effect is still a necessary current contributor after its production.

| Case | Claim to test | [Fixed production](readings/revision-fixed-production.json) | [Every matching way](readings/revision-every-matching-way.json) | [Retained state](readings/revision-retained-state.json) |
| --- | --- | --- | --- | --- |
| Air is illuminated by the sun. On Aquinas’s account the air cannot retain this light of itself. The sun’s action ceases. No other source acts. | Infer that the illuminated state immediately ceases. | [yes](results/revision-fixed-production-before.json) | [yes](results/revision-every-matching-way-before.json) | [yes](results/revision-retained-state-accessible.json) |
| Water heated by fire has received a form of heat which on Aquinas’s account it can retain for a time. The heating action stops. No other source acts. | Infer that the heated state immediately ceases. | [yes](results/revision-fixed-production-before.json) | [yes](results/revision-every-matching-way-before.json) | [no](results/revision-retained-state-accessible.json) |

[Proposed reading](readings/reconsideration.json) — Use the requirement of present support. A completed production may leave its effect supported by the recipient, temporarily or while a stable arrangement endures.

Withdrawal after heating can leave the water warm. Withdrawal of sole illumination immediately removes the light under Aquinas’s assumptions. The original production still needs the source in both cases.

**Limit** — Retention capacities and the distinction between stable and temporary support are supplied. Neither the physical accuracy of the examples nor a requirement that every active order have a first is proved here.

**Proofs** — [`scope`](results/reconsideration-scope.json) · [`returns`](results/reconsideration-returns.json)

## Sources

* [Alfred Freddoso, Medieval Aristotelianism and the Case against Secondary Causation in Nature](../../sources/alfred-freddoso-medieval-aristotelianism-and-the-case-against-secondary-causation-in.json)
* [Thomas Aquinas, Summa theologiae](../../sources/thomas-aquinas-summa-theologiae.json)
* [Thomas Oberle, Grounding, Infinite Regress, and the Thomistic Cosmological Argument, 2022](../../sources/thomas-oberle-grounding-infinite-regress-and-the-thomistic-cosmological-argument.json)
* [William Wainwright, Monotheism, Stanford Encyclopedia of Philosophy](../../sources/william-wainwright-monotheism-stanford-encyclopedia-of-philosophy.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
