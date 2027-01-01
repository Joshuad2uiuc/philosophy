# Agrippa · The skeptical trilemma

Can a demand for reasons end with an independently warranted premise, or is any such stop open to a fresh challenge?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/SkepticalTrilemma/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/SkepticalTrilemma/Readings.lean) · [Comparison](../../../Philosophy/Arguments/SkepticalTrilemma/Comparison.lean) · [Revision](../../../Philosophy/Arguments/SkepticalTrilemma.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The challenge to a starting point](readings/original.json) | A claim lacks grounding if and only if at least one of three things can happen when we trace its required reasons. We can reach an unwarranted stopping point, enter a cycle, or continue forever without repeating a claim. An unwarranted stopping point is a claim, possibly the starting claim, with no required reasons and no independent warrant. | [`failure_iff`](results/original-failure-iff.json) |
| [Knowledge of first premises](readings/contrast.json) | The claim about pores is grounded if and only if the claim about emanations has independent warrant. | [`observation_iff`](results/contrast-observation-iff.json) |

## Alternative assumptions

* [Does the presence of a circular defense defeat a claim with another independent route?](readings/alternatives.json)
* [Can every disputant justify a claim without a common defense?](readings/boundary.json)

## Related arguments

Can a cause learned from an effect subsequently explain it without borrowing the very warrant in dispute?

* [Reciprocal · Does taking each assertion as the other's authority defeat the defense of pores?](readings/exchange-reciprocal.json)
* [Discover · Under what grants can the fact of nearness be learned?](readings/exchange-discover.json)
* [Purpose · Can an explanation be supported when learning its explanatory factor depended on observing the fact to be explained?](readings/exchange-purpose.json)
* [Debt · Which apparent starting points would reintroduce a genuine cycle?](readings/exchange-debt.json)
* [Causal · Can the same observed regularities support learning the fact yet fail the explanatory requirement?](readings/exchange-causal.json)
* [Credentials · If the right to the sign rule is challenged, what controls support for the explanation?](readings/exchange-credentials.json)

## Comparing interpretations

Does this defender have a route that answers the charge of perpetually borrowing support?

Count one available defense at a time. An edge is an objectively adequate reason for its predecessor and the defender must be able to give it at that point. Accept a route ending in independent warrant or a single nonrepeating continuation available at every challenge. These are alternatives in our reconstruction. The verdict concerns structural adequacy of a defense only. It does not certify personal knowledge.

| Case | Claim to test | [Finite defense](readings/comparison-finite-defense.json) | [Reasons individually at hand](readings/comparison-reasons-individually-at-hand.json) | [Replies in place](readings/comparison-replies-in-place.json) |
| --- | --- | --- | --- | --- |
| A disputed premise is offered without a reason or any independent standing. | This supplies an adequate route. | [no](results/comparison-finite-defense-start.json) | [no](results/comparison-reasons-individually-at-hand-start.json) | [no](results/comparison-replies-in-place-start.json) |
| A disputed claim is supported by one reason the defender can supply. That reason is independently warranted and needs no demonstration. | This supplies an adequate route. | [yes](results/comparison-finite-defense-start.json) | [yes](results/comparison-reasons-individually-at-hand-start.json) | [yes](results/comparison-replies-in-place-start.json) |
| The only reason offered for pores is emanation. Its only support is pores. Neither has independent warrant. | The pair supplies an adequate route. | [no](results/comparison-finite-defense-start.json) | [no](results/comparison-reasons-individually-at-hand-start.json) | [no](results/comparison-replies-in-place-start.json) |
| Each numbered reason has the next as its ground. The defender can supply every successor when challenged. No reason repeats or has independent warrant. | This supplies an adequate route. | [no](results/comparison-finite-defense-line.json) | [yes](results/comparison-reasons-individually-at-hand-line.json) | [yes](results/comparison-replies-in-place-line.json) |
| The objective chain is the same. The defender can recite every sentence separately but offers the wrong reason at the first challenge and cannot correct the order. | The individually accessible reasons supply an adequate route. | [no](results/comparison-finite-defense-stock.json) | [yes](results/comparison-reasons-individually-at-hand-stock.json) | [no](results/comparison-replies-in-place-stock.json) |
| For any chosen finite length the defender can supply a chain of that length. The first reply fixes the length. Each branch then dies at an unsupported claim. No other route is available. | This supplies an adequate route. | [no](results/comparison-finite-defense-fork.json) | [no](results/comparison-reasons-individually-at-hand-fork.json) | [no](results/comparison-replies-in-place-fork.json) |
| A choice of first reply leads either to an unsupported stop or to the line case. The defender can take either. They are alternative grounds. | The claim has an adequate route. | [no](results/comparison-finite-defense-option.json) | [yes](results/comparison-reasons-individually-at-hand-option.json) | [yes](results/comparison-replies-in-place-option.json) |
| The pores argument is circular. Independently, another available demonstration of pores rests on an immediate warranted observation. | The claim about pores has an adequate route. | [yes](results/comparison-finite-defense-mixed.json) | [yes](results/comparison-reasons-individually-at-hand-mixed.json) | [yes](results/comparison-replies-in-place-mixed.json) |

## Revisiting the inference

**Common ground** — Allow an available finite defense ending at a primary truth. Ask whether its standing supports this learner's conviction in the face of an opposed starting point.

**Assumption under review** — Withdraw the assumption that independently warranted endpoints settle the comparison for every learner.

| Case | Claim to test | [Finite defense](readings/revision-finite-defense.json) | [Ordered answer](readings/revision-ordered-answer.json) | [Relative conviction](readings/revision-relative-conviction.json) | [Strict preference](readings/revision-strict-preference.json) |
| --- | --- | --- | --- | --- | --- |
| A single available defense leads to an independently granted basic truth. The learner's conviction in it is 4 against 2 in the conclusion and 1 in the opposing starting point. Only order matters. | Count the defense as meeting this comparative demand. | [yes](results/revision-finite-defense-structural.json) | [yes](results/revision-ordered-answer-structural.json) | [yes](results/revision-relative-conviction-results.json) | [yes](results/revision-strict-preference-results.json) |
| Same granted premise, conclusion, route and first two rankings. The learner now has conviction 5 in an erroneous opposing starting point. | Count the defense as meeting this comparative demand. | [yes](results/revision-finite-defense-structural.json) | [yes](results/revision-ordered-answer-structural.json) | [no](results/revision-relative-conviction-results.json) | [no](results/revision-strict-preference-results.json) |

[Proposed reading](readings/reconsideration.json) — For the comparative demand on a demonstration assess the learner’s conviction in the premise relative to the conclusion and its rival.

A more convincing error can defeat this demand while the same route remains available.

**Limit** — The ranking does not establish freedom from doubt. A tie distinguishes two readings.

**Proofs** — [`structural`](results/reconsideration-structural.json) · [`returned`](results/reconsideration-returned.json)

## Sources

* [Aristotle, Posterior Analytics, trans. G. R. G. Mure](../../sources/aristotle-posterior-analytics-trans-g-r-g-mure-2.json)
* [Diego E. Machuca, The Pyrrhonian Argument from Possible Disagreement](../../sources/diego-e-machuca-the-pyrrhonian-argument-from-possible-disagreement.json)
* [Diogenes Laertius, Lives of the Eminent Philosophers, trans. R. D. Hicks](../../sources/diogenes-laertius-lives-of-the-eminent-philosophers-trans-r-d-hicks-2.json)
* [Peter Klein, Human Knowledge and the Infinite Regress of Reasons](../../sources/peter-klein-human-knowledge-and-the-infinite-regress-of-reasons.json)
* [Podlaskowski and Smith, Infinitism and Epistemic Normativity](../../sources/podlaskowski-and-smith-infinitism-and-epistemic-normativity.json)
* [Sextus Empiricus, Outlines of Pyrrhonism](../../sources/sextus-empiricus-outlines-of-pyrrhonism.json)
* [Stephen Gaukroger, contribution to The Cambridge Companion to Early Modern Philosophy](../../sources/stephen-gaukroger-contribution-to-the-cambridge-companion-to-early-modern-philosophy.json)
* [Thomas Aquinas, Commentary on the Posterior Analytics, trans. Fabian Larcher](../../sources/thomas-aquinas-commentary-on-the-posterior-analytics-trans-fabian-larcher.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
