# Descartes · The dream argument

Must a dream that matches my present experience count against my knowledge that I am by a fire?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Dream/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Dream/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Dream/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Dream.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Doubt at the fireside](readings/original.json) | Whatever rule connects observations to belief, the observer neither knows that p is true nor knows that they are not dreaming. | [`dream_defeat`](results/original-dream-defeat.json) |
| [Relevant alternatives](readings/contrast.json) | Under the waking comparison, the person knows they are by a fire. A different hearth remains possible, so the person does not know that it is this particular hearth. Under the unrestricted comparison, even being by a fire is unknown. | [`Situation.relevance_rival`](results/contrast-situation-relevance-rival.json) |

## Alternative assumptions

* [Which newly attended possibility defeats the fireside attribution?](readings/alternatives.json)
* [Does a matching dream at each finite depth imply a single dream matching the whole record?](readings/boundary.json)

## Related arguments

Does Moore’s inability to exhibit his evidence of waking give the meditator a matching dream that defeats knowledge?

* [Display · Does inability to show wakefulness defeat knowledge of both waking and p?](readings/exchange-display.json)
* [Combine · Can failure to show wakefulness establish a single publicly matching sleeper and defeat private knowledge?](readings/exchange-combine.json)
* [Duplicate · A matching error dream exists and defeats both knowledge claims under any belief rule.](readings/exchange-duplicate.json)
* [Moore · Can Moore establish two hands by knowing where he indicates them while lacking an exhibit settling waking?](readings/exchange-moore.json)

## Comparing interpretations

An unanswerable challenge from a dream undermines the reflective assurance sought in Meditation I.

A claim is settled for the inquirer only when it holds throughout the possibilities the available evidence leaves open, including admissible accounts of what occurs in dreams. In a test of genuine affirmation restrict to possibilities with actual affirmation. No indicates that the inference may fail.

| Case | Claim to test | [Appearing to judge](readings/comparison-appearing-to-judge.json) | [Actual commitments](readings/comparison-actual-commitments.json) | [Reflective assurance](readings/comparison-reflective-assurance.json) | [Rational acts](readings/comparison-rational-acts.json) |
| --- | --- | --- | --- | --- | --- |
| A genuine waking judgment by the fire. A matching fireless dream contains equally convincing appearances of the checks, including an apparent judgment of the fire. | The apparent checks alone settle that the inquirer is by the fire. | [no](results/comparison-appearing-to-judge-thin.json) | [no](results/comparison-actual-commitments-thick.json) | [no](results/comparison-reflective-assurance-revision.json) | [no](results/comparison-rational-acts-rational-only.json) |
| Apparent checks match while the inquirer dreams only of judging. | There is a genuine false affirmation of wakefulness. | [no](results/comparison-appearing-to-judge-thin.json) | [no](results/comparison-actual-commitments-thick.json) | [no](results/comparison-reflective-assurance-revision.json) | [no](results/comparison-rational-acts-rational-only.json) |
| Genuine attempts to judge occur asleep, including one falsely affirming wakefulness under the very same apparent checks. | A matching dream defeats security against falsely affirming that one is awake. | [yes](results/comparison-appearing-to-judge-thin.json) | [yes](results/comparison-actual-commitments-thick.json) | [yes](results/comparison-reflective-assurance-revision.json) | [no](results/comparison-rational-acts-rational-only.json) |
| The inquirer can exclude genuine affirmations in every dreaming case. | Genuinely affirming wakefulness cannot be mistaken on that ground. | [no](results/comparison-appearing-to-judge-thin.json) | [yes](results/comparison-actual-commitments-thick.json) | [yes](results/comparison-reflective-assurance-revision.json) | [yes](results/comparison-rational-acts-rational-only.json) |
| Dream judgments in fact are merely imagined. Reflection leaves open the rival account in strong. | The inquirer has the required assurance that a genuine affirmation of wakefulness is immune to error. | [no](results/comparison-appearing-to-judge-thin.json) | [yes](results/comparison-actual-commitments-thick.json) | [no](results/comparison-reflective-assurance-revision.json) | [no](results/comparison-rational-acts-rational-only.json) |
| The inquirer can exclude genuine dream affirmations. A waking illusion without fire matches an actual affirmation of the fire. | Genuinely affirming the fire is equally secure. | [no](results/comparison-appearing-to-judge-thin.json) | [no](results/comparison-actual-commitments-thick.json) | [no](results/comparison-reflective-assurance-revision.json) | [no](results/comparison-rational-acts-rational-only.json) |
| A sleeper is at a real fire. In every matching case a fire is present. | The truth of the fireside judgment survives this dream test. | [yes](results/comparison-appearing-to-judge-thin.json) | [yes](results/comparison-actual-commitments-thick.json) | [yes](results/comparison-reflective-assurance-revision.json) | [yes](results/comparison-rational-acts-rational-only.json) |

## Revisiting the inference

**Common ground** — A mistaken affirmation requires genuine commitment. Assess security across the relevant possible occasions.

**Assumption under review** — Every genuine judgment in the set of matching scenes affirms wakefulness.

| Case | Claim to test | [Reflective assurance](readings/revision-reflective-assurance.json) | [Actual commitments](readings/revision-actual-commitments.json) | [Reflective assurance of an affirmation](readings/revision-reflective-assurance-of-an-affirmation.json) |
| --- | --- | --- | --- | --- |
| The actual account admits a real waking affirmation and simulated judgments asleep. A rival account adds a serious sleeping judgment with the same apparent fire scene. The sleeper recognizes earlier dreaming and affirms she is still dreaming, without endorsing wakefulness. | Genuine affirmation of being awake is protected against these alternatives. | [no](results/revision-reflective-assurance-old.json) | [yes](results/revision-actual-commitments-old.json) | [yes](results/revision-reflective-assurance-of-an-affirmation-content.json) |
| Keep the actual account, scene and serious mode fixed. In the rival the sleeper recognizes earlier dreaming but genuinely concludes that she has now awakened. | Genuine affirmation of being awake is protected against these alternatives. | [no](results/revision-reflective-assurance-old.json) | [yes](results/revision-actual-commitments-old.json) | [no](results/revision-reflective-assurance-of-an-affirmation-content.json) |

[Proposed reading](readings/reconsideration.json) — Restrict the reflective comparison to affirmations of the proposition at issue.

Recognizing the current dream differs from recognizing a previous dream while falsely judging oneself awake.

**Limit** — The safety of an affirmation does not entail its occurrence. The content labels require independent grounds.

**Proofs** — [`criterion`](results/reconsideration-criterion.json) · [`prior_panel`](results/reconsideration-prior-panel.json)

## Sources

* [Annalisa Coliva, Moore’s Proof](../../sources/annalisa-coliva-moores-proof.json)
* [David Lewis, Elusive Knowledge, 1996](../../sources/david-lewis-elusive-knowledge-1996.json)
* [Ernest Sosa, Dreams and Philosophy](../../sources/ernest-sosa-dreams-and-philosophy.json)
* [G. E. Moore, Proof of an External World](../../sources/g-e-moore-proof-of-an-external-world.json)
* [Jennifer Windt and Thomas Metzinger, The Philosophy of Dreaming and Self-Consciousness](../../sources/jennifer-windt-and-thomas-metzinger-the-philosophy-of-dreaming-and-self.json)
* [Matthew Soteriou, Dreams, Agency, and Judgement](../../sources/matthew-soteriou-dreams-agency-and-judgement.json)
* [René Descartes, Fifth Replies, adapted by Jonathan Bennett](../../sources/rene-descartes-fifth-replies-adapted-by-jonathan-bennett.json)
* [René Descartes, Meditations on First Philosophy, adapted by Jonathan Bennett](../../sources/rene-descartes-meditations-on-first-philosophy-adapted-by-jonathan-bennett.json)
* [Thomas Hobbes and René Descartes, Third Objections and Replies, adapted by Jonathan Bennett](../../sources/thomas-hobbes-and-rene-descartes-third-objections-and-replies-adapted-by-jonathan.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
