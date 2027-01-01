# Nozick · The experience machine

Does declining a simulated life reveal that actually doing something matters, or could the same person also decline to leave the machine?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/ExperienceMachine/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/ExperienceMachine/Readings.lean) · [Comparison](../../../Philosophy/Arguments/ExperienceMachine/Comparison.lean) · [Revision](../../../Philosophy/Arguments/ExperienceMachine.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Actual achievement](readings/original.json) | A ranking of experience records can reproduce every comparison of lives if and only if every life ties with the life the machine assigns to its record. | [`simulation_test`](results/original-simulation-test.json) |
| [Reluctance to leave a familiar life](readings/contrast.json) | Experience alone can represent the underlying ranking. The choice favors the novelist’s life when outside the machine and favors the machine when already inside. | [`inertia_only`](results/contrast-inertia-only.json) |

## Alternative assumptions

* [Can paired refusal margins recover a preference for real authorship when attachment to the status quo differs across scenarios?](readings/alternatives.json)
* [Does matching public credit reveal a preference for writing itself?](readings/boundary.json)

## Related arguments

If the machine delivers the real result, does living one’s life require performing the act, being able to refuse it, or both?

* [Black · Preserve an actual assessment under standby while removing the refusal option.](readings/exchange-black.json)
* [Simple · Can direct execution and veto each explain a preference for free over fixed?](readings/exchange-simple.json)
* [Joint · When can the ranking depend only on experience?](readings/exchange-joint.json)
* [Fallible · Can one prediction error change the experience-only verdict?](readings/exchange-fallible.json)
* [Choice · Does a preference for personal action identify personal benefit?](readings/exchange-choice.json)

## Comparing interpretations

Which responses force a stable preference for actual writing or demonstrate choosing it under both descriptions?

Only strict responses count. Compare real authorship R with a simulated experience S. A paired comparison uses the same two lives and the same individual, with familiarity reversed. Call a ranking intrinsic here when familiarity is removed. An intrinsic ranking of R above S cannot be inferred from a mere choice with a possible favorable influence. A question about choosing R twice asks only about observed overlap under every pairing compatible with the facts. A claim about every experience-only ranking is limited to that subject’s ranking.

| Case | Claim to test | [Transparent choice](readings/comparison-transparent-choice.json) | [Familiarity alone](readings/comparison-familiarity-alone.json) | [Sensitivity to wording](readings/comparison-sensitivity-to-wording.json) |
| --- | --- | --- | --- | --- |
| R is familiar. One person declines S. The lives have equal felt histories. Familiarity could favor R. | The person intrinsically ranks R above S. | [yes](results/comparison-transparent-choice-direct.json) | [no](results/comparison-familiarity-alone-bias.json) | [no](results/comparison-sensitivity-to-wording-bias.json) |
| S is familiar. One person strictly chooses R. Equal felt histories, no favorable influence toward R, and familiarity can only favor S. | The person intrinsically ranks R above S. | [yes](results/comparison-transparent-choice-switch.json) | [yes](results/comparison-familiarity-alone-switch.json) | [yes](results/comparison-sensitivity-to-wording-switch.json) |
| The same person stays in R when R is familiar and in S when S is familiar. Equal felt histories and possible nonnegative familiarity costs. | The underlying ranking ties R with S. | [invalid](results/comparison-transparent-choice-clash.json) | [no](results/comparison-familiarity-alone-bias.json) | [no](results/comparison-sensitivity-to-wording-bias.json) |
| A strict welfare ranking, independent of presentation and moral duties, places R above S despite exactly equal felt histories. | An experience-only account of that welfare ranking fails. | [yes](results/comparison-transparent-choice-welfare.json) | [yes](results/comparison-familiarity-alone-welfare.json) | [yes](results/comparison-sensitivity-to-wording-welfare.json) |
| A presentation-independent welfare ranking places R above S. R also has a more pleasurable felt history. | The same refutation of experience-only welfare follows. | [no](results/comparison-transparent-choice-quality.json) | [no](results/comparison-familiarity-alone-quality.json) | [no](results/comparison-sensitivity-to-wording-quality.json) |
| The same five people answer both frames. Four choose R with R familiar and three choose R with S familiar. Only the totals are known and wording may differ. | A strict majority of the five chose R both times. | [invalid](results/comparison-transparent-choice-count-clash.json) | [yes](results/comparison-familiarity-alone-nesting.json) | [no](results/comparison-sensitivity-to-wording-cross.json) |
| Same five and two differently worded frames. Four choose R in each. | A strict majority chose R both times. | [yes](results/comparison-transparent-choice-large.json) | [yes](results/comparison-familiarity-alone-large.json) | [yes](results/comparison-sensitivity-to-wording-large.json) |
| Two disjoint groups of five each give four choices of R under their assigned frames. | Some respondent is demonstrated to choose R under both frames. | [no](results/comparison-transparent-choice-separate.json) | [no](results/comparison-familiarity-alone-separate.json) | [no](results/comparison-sensitivity-to-wording-separate.json) |

## Revisiting the inference

**Common ground** — If all influences apart from the stable ranking weakly favor staying, strictly choosing reality from a simulated life indicates a positive gap.

**Assumption under review** — The chooser fully believes the stipulated equivalence of the felt histories.

| Case | Claim to test | [Familiarity alone](readings/revision-familiarity-alone.json) | [Framing](readings/revision-framing.json) | [Perceived risks](readings/revision-perceived-risks.json) |
| --- | --- | --- | --- | --- |
| A familiar simulation and a real life are stipulated to feel alike. The respondent strictly chooses to leave. Wording is controlled. Any familiarity advantage favors staying. The perceived experiential loss from mishaps is the same on both sides. | The respondent strictly prefers reality when the imagined risks are removed. | [yes](results/revision-familiarity-alone-inherited.json) | [yes](results/revision-framing-inherited.json) | [yes](results/revision-perceived-risks-revised.json) |
| Same choice and stipulated lives. The respondent fears a greater experiential loss from future machine failure than from mishaps outside. No upper bound is given. | The respondent strictly prefers reality when the imagined risks are removed. | [yes](results/revision-familiarity-alone-inherited.json) | [yes](results/revision-framing-inherited.json) | [no](results/revision-perceived-risks-revised.json) |

[Proposed reading](readings/reconsideration.json) — Infer a positive stable gap from departure under controlled wording when the perceived excess loss of simulation does not exceed its familiarity advantage.

A familiarity-related fall in perceived loss can preserve nesting of the votes even when repeated real votes do not reveal the risk-free ranking.

**Limit** — The additive loss model is proposed. The argument does not establish how a person prices imagined risks or whether personal preference measures welfare.

**Proofs** — [`initial`](results/reconsideration-initial.json) · [`original`](results/reconsideration-original.json)

## Sources

* [Dan Weijers, Intuitive Biases in Judgments about Thought Experiments](../../sources/dan-weijers-intuitive-biases-in-judgments-about-thought-experiments.json)
* [Dan Weijers, Nozick’s experience machine is dead, long live the experience machine! (2014)](../../sources/dan-weijers-nozicks-experience-machine-is-dead-long-live-the-experience-machine-2014.json)
* [Felipe De Brigard, If you like it, does it matter if it’s real? (2010)](../../sources/felipe-de-brigard-if-you-like-it-does-it-matter-if-its-real-2010.json)
* [Frank Hindriks and Igor Douven, Nozick’s experience machine: An empirical study](../../sources/frank-hindriks-and-igor-douven-nozicks-experience-machine-an-empirical-study.json)
* [Harry G. Frankfurt, Alternate Possibilities and Moral Responsibility (1969)](../../sources/harry-g-frankfurt-alternate-possibilities-and-moral-responsibility-1969-2.json)
* [Rach Cosker-Rowland, Our Intuitions About the Experience Machine (2017)](../../sources/rach-cosker-rowland-our-intuitions-about-the-experience-machine-2017.json)
* [Robert Nozick, Anarchy, State, and Utopia (1974)](../../sources/robert-nozick-anarchy-state-and-utopia-1974.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
