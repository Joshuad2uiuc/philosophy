# Brandom · Incompatibility and inference

Can a list of incompatible pairs preserve every inference when three claims clash only together?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Incompatibility/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Incompatibility/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Incompatibility/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Incompatibility.lean)

[Transfer to finite NMMS](../../../Docs/Connections.md#defeasible-reasons)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Pairs in the original vocabulary](readings/original.json) | The original rule and the pair rule agree on whether X entails p for every set X and every sentence p if and only if every set the original rule marks incoherent contains a pair it marks incoherent, allowing repetition. | [`single_consequences`](results/original-single-consequences.json) |
| [Pairs that include conjunctions](readings/contrast.json) | The two rules agree on every set of sentences, including infinite sets. | [`enriched_recovery`](results/contrast-enriched-recovery.json) |

## Alternative assumptions

* [Can one restrict auxiliary challenges to finite sets?](readings/alternatives.json)
* [Does checking every compound against every old context preserve old inferences?](readings/boundary.json)

## Related arguments

When can truth at every maximal coherent world replace Brandom’s test against all incompatible challenges?

* [Local · W is a world iff W is maximal by inclusion among coherent sets.](readings/exchange-local.json)
* [Direct · Does E coincide with P on single conclusions?](readings/exchange-direct.json)
* [Enough · E coincides with P for every nonempty list of conclusions.](readings/exchange-enough.json)
* [All · E coincides with P even for an empty conclusion.](readings/exchange-all.json)

## Comparing interpretations

Does the incompatibility test license what follows on the stated information, including a material reason that further information can defeat?

Yes means the current premises suffice to support the conclusion. No withholds that inference. Keep the archived fruit clashes strict. For the program use the successive additions in Hlobil and Brandom's example, through disconnection of power, with no battery. Test the reason as it stands at each stage. Later stages are genuine possible additions. Unmentioned changes have not been established.

| Case | Claim to test | [Survival](readings/comparison-survival.json) | [Current record](readings/comparison-current-record.json) | [Preserve inputs](readings/comparison-preserve-inputs.json) |
| --- | --- | --- | --- | --- |
| The fruit is a red blackberry. | It is unripe. | [yes](results/comparison-survival-stable.json) | [yes](results/comparison-current-record-stable.json) | [yes](results/comparison-preserve-inputs-stable.json) |
| No fruit premises. | It is a blackberry. | [no](results/comparison-survival-stable.json) | [no](results/comparison-current-record-stable.json) | [no](results/comparison-preserve-inputs-stable.json) |
| A monochromatic swatch is crimson. Green excludes both crimson and red. Keep this exclusion fixed and assume no further challenges to red. | It is red. | [yes](results/comparison-survival-stable.json) | [yes](results/comparison-current-record-stable.json) | [yes](results/comparison-preserve-inputs-stable.json) |
| I press the designated key. No change is reported. | The program starts. | [no](results/comparison-survival-future.json) | [yes](results/comparison-current-record-now.json) | [yes](results/comparison-preserve-inputs-restricted.json) |
| Also, Dan changed the code to require another key. | The program starts. | [no](results/comparison-survival-future.json) | [no](results/comparison-current-record-now.json) | [no](results/comparison-preserve-inputs-restricted.json) |
| As in rewrite. | The program does not start. | [no](results/comparison-survival-future.json) | [yes](results/comparison-current-record-now.json) | [yes](results/comparison-preserve-inputs-restricted.json) |
| Ulf has subsequently restored the original code. The earlier facts remain. | The program starts. | [no](results/comparison-survival-future.json) | [yes](results/comparison-current-record-now.json) | [yes](results/comparison-preserve-inputs-restricted.json) |
| All preceding program facts. The computer is also unplugged and has no backup. | The program starts. | [no](results/comparison-survival-future.json) | [no](results/comparison-current-record-now.json) | [no](results/comparison-preserve-inputs-restricted.json) |
| As in unplug. | The program does not start. | [yes](results/comparison-survival-future.json) | [yes](results/comparison-current-record-now.json) | [yes](results/comparison-preserve-inputs-restricted.json) |

## Revisiting the inference

**Common ground** — Test the conclusion against every relevant variation by inclusion of its incompatible challenges.

**Assumption under review** — One fixed range of additions serves every question at a given starting situation.

| Case | Claim to test | [Current](readings/revision-current.json) | [All changes](readings/revision-all-changes.json) | [Specified selection](readings/revision-specified-selection.json) |
| --- | --- | --- | --- | --- |
| Only copper coins are in the pocket. Vary which existing coin is chosen, leaving the stock alone. | The chosen coin must be copper. | [yes](results/revision-current-old.json) | [no](results/revision-all-changes-old.json) | [yes](results/revision-specified-selection-real-draw.json) |
| Same starting pocket. This time one may add a silver coin before choosing any coin in the pocket. | The chosen coin must be copper. | [yes](results/revision-current-old.json) | [no](results/revision-all-changes-old.json) | [no](results/revision-specified-selection-real-draw.json) |

[Proposed reading](readings/reconsideration.json) — Specify what the question permits us to vary before testing incompatibilities. Require a possible selection to predict its result.

The pocket supports a prediction across the original stock. Adding a selectable silver coin defeats that prediction.

**Limit** — The available draws are stipulated by the operation. General laws and the sources of counterfactual relevance remain open.

**Proofs** — [`all_draws`](results/reconsideration-all-draws.json) · [`old_scope`](results/reconsideration-old-scope.json)

## Sources

* [A Nonmonotonic Sequent Calculus for Inferentialist Expressivists](../../logics/reasons/sources/hlobil-nmm.json)
* [Reasons for Logic, Logic for Reasons](../../logics/reasons/sources/reasons-for-logic.json)
* [Giacomo Turbanti, Modality in Brandom’s Incompatibility Semantics](../../sources/giacomo-turbanti-modality-in-brandoms-incompatibility-semantics.json)
* [Jaroslav Peregrin, Brandom’s Incompatibility Semantics](../../sources/jaroslav-peregrin-brandoms-incompatibility-semantics.json)
* [Robert Brandom, Between Saying and Doing (2008)](../../sources/robert-brandom-between-saying-and-doing-2008.json)
* [Robert Brandom, Modality and Normativity](../../sources/robert-brandom-modality-and-normativity.json)
* [Robert Brandom with Alp Aker, formal appendices to Between Saying and Doing (2008)](../../sources/robert-brandom-with-alp-aker-formal-appendices-to-between-saying-and-doing-2008.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
