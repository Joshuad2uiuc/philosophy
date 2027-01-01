# Duhem and Quine · Underdetermination

When does a failed prediction rule out a theory if its supporting assumptions can change?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Underdetermination/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Underdetermination/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Underdetermination/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Underdetermination.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Testing a whole optical system](readings/original.json) | No single allowed choice of auxiliary assumptions lets the theory match all the recorded outcomes if and only if every allowed choice yields a wrong prediction on at least one of the tests. The test that exposes the mismatch may vary with the choice. | [`refutation_iff`](results/original-refutation-iff.json) |
| [Revising the wider system](readings/contrast.json) | A present signal with normal wiring predicts the wrong signal reading. Reversing the wiring or denying the signal separately fits that reading. Only the absent signal can fit both readings. | [`two_repairs`](results/contrast-two-repairs.json) |

## Alternative assumptions

* [Can ordering the same controls differently discriminate under wiring drift?](readings/alternatives.json)
* [Can two equally concise descriptions of one failed experiment recommend opposite repairs?](readings/boundary.json)

## Related arguments

If Foucault's comparison could rule out the particle hypothesis, would that establish the mechanical wave theory?

* [Old · Does the observed direction exclude the emission system with its old equation?](readings/exchange-old.json)
* [Constant · Can the particle hypothesis be retained with one common factor across media?](readings/exchange-constant.json)
* [Rule · Can a single law fit every comparison with the reciprocal even if a single factor fails?](readings/exchange-rule.json)
* [Reversible · What becomes of the previous two repairs if reversing the media must invert the ratio?](readings/exchange-reversible.json)
* [Options · Does rejecting the old emission account leave only mechanical vibration?](readings/exchange-options.json)
* [Probe · When would one additional test identify all three?](readings/exchange-probe.json)

## Comparing interpretations

Does a zero live reading count against the signal hypothesis, even when one can blame the wiring?

Yes means the evidence strictly decreases the probability of a signal. No withholds that conclusion. Use the archived exact binary meter. Each tuple gives positive prior masses in order signal normal, signal reversed, no signal normal, no signal reversed. Reversal flips both tests. Condition on a zero live reading and only on that unless an extra check is specified. Logical refutation is stronger and will also be tested.

| Case | Claim to test | [Elimination](readings/comparison-elimination.json) | [Evidential impact](readings/comparison-evidential-impact.json) | [Decision](readings/comparison-decision.json) |
| --- | --- | --- | --- | --- |
| Weights (3,1,3,1). | The evidence counts against the signal. | [no](results/comparison-elimination-elimination.json) | [yes](results/comparison-evidential-impact-comparison.json) | [yes](results/comparison-decision-comparison.json) |
| Weights (27,9,3,1). | The evidence counts against the signal. | [no](results/comparison-elimination-elimination.json) | [yes](results/comparison-evidential-impact-comparison.json) | [no](results/comparison-decision-comparison.json) |
| Weights (1,1,1,1). | The evidence counts against the signal. | [no](results/comparison-elimination-elimination.json) | [no](results/comparison-evidential-impact-comparison.json) | [no](results/comparison-decision-comparison.json) |
| Weights (1,3,9,27). | The evidence counts against the signal. | [no](results/comparison-elimination-elimination.json) | [no](results/comparison-evidential-impact-comparison.json) | [yes](results/comparison-decision-comparison.json) |
| Weights (1,1,9,9). | The evidence counts against the signal. | [no](results/comparison-elimination-elimination.json) | [no](results/comparison-evidential-impact-comparison.json) | [yes](results/comparison-decision-comparison.json) |
| Weights (10,5,1,4). | The evidence counts against the signal. | [no](results/comparison-elimination-elimination.json) | [no](results/comparison-evidential-impact-comparison.json) | [no](results/comparison-decision-comparison.json) |
| Weights (27,9,3,1). A zero input also gives zero on the same wiring. | The evidence counts against the signal. | [yes](results/comparison-elimination-elimination.json) | [yes](results/comparison-evidential-impact-control.json) | [yes](results/comparison-decision-control.json) |
| Weights (3,1,3,1). A zero input gives one on the same wiring. | The evidence counts against the signal. | [no](results/comparison-elimination-elimination.json) | [no](results/comparison-evidential-impact-control.json) | [no](results/comparison-decision-control.json) |

## Revisiting the inference

**Common ground** — A test bears on the conjunction. Distinguish a signal's loss of support under conditioning from elimination.

**Assumption under review** — The calibration has the very same error state as the live exposure.

| Case | Claim to test | [Eliminate](readings/revision-eliminate.json) | [Lower](readings/revision-lower.json) | [Conditional across arrangements](readings/revision-conditional-across-arrangements.json) |
| --- | --- | --- | --- | --- |
| The meter gives zero on a live exposure and on zero-input controls before and after. One error state governs all readings. Prior masses for signal normal, signal reversed, absent normal, absent reversed are 1,3,1,3. | The evidence must strictly lower the probability of a signal. | [yes](results/revision-eliminate-inherited.json) | [yes](results/revision-lower-inherited.json) | [yes](results/revision-conditional-across-arrangements-conditioning.json) |
| Same readings and live prior. A temporary live reversal could disappear before the final control. The allowed arrangements include controls that always give normal readings whatever happens during exposure. | The evidence must strictly lower the probability of a signal. | [yes](results/revision-eliminate-inherited.json) | [yes](results/revision-lower-inherited.json) | [no](results/revision-conditional-across-arrangements-conditioning.json) |

[Proposed reading](readings/reconsideration.json) — State how the controls constrain the live exposure before diagnosing a change in support.

The same controls eliminate the signal on fixed wiring yet need not even lower its probability if a temporary fault could leave both controls untouched.

**Limit** — These binary readings and masses illustrate a problem with temporary failures. They give no numerical conclusion about Sobral.

**Proofs** — [`inherited`](results/reconsideration-inherited.json) · [`singleton`](results/reconsideration-singleton.json)

## Sources

* [F. W. Dyson, A. S. Eddington and C. Davidson, A Determination of the Deflection of Light by the Sun’s Gravitational Field (1920)](../../sources/f-w-dyson-a-s-eddington-and-c-davidson-a-determination-of-the-deflection-of-light-by.json)
* [Jon Dorling, Further Illustrations of the Bayesian Solution of Duhem’s Problem (1982 manuscript)](../../sources/jon-dorling-further-illustrations-of-the-bayesian-solution-of-duhems-problem-1982.json)
* [Léon Foucault, Sur les vitesses relatives de la lumière dans l’air et dans l’eau (1853)](../../sources/leon-foucault-sur-les-vitesses-relatives-de-la-lumiere-dans-lair-et-dans-leau-1853.json)
* [P. Kyle Stanford, Underdetermination of Scientific Theory, Stanford Encyclopedia of Philosophy](../../sources/p-kyle-stanford-underdetermination-of-scientific-theory-stanford-encyclopedia-of.json)
* [Pierre Duhem, La théorie physique (1906)](../../sources/pierre-duhem-la-theorie-physique-1906.json)
* [Pierre Marquis and Nicolas Schwind, Lost in Translation (IJCAI 2011)](../../sources/pierre-marquis-and-nicolas-schwind-lost-in-translation-ijcai-2011.json)
* [Richard Jeffrey, Subjective Probability (2001 manuscript)](../../sources/richard-jeffrey-subjective-probability-2001-manuscript.json)
* [Vincenzo Crupi, Katya Tentori and Michel Gonzalez, On Bayesian Measures of Evidential Support](../../sources/vincenzo-crupi-katya-tentori-and-michel-gonzalez-on-bayesian-measures-of-evidential.json)
* [W. V. O. Quine, Two Dogmas of Empiricism (1951)](../../sources/w-v-o-quine-two-dogmas-of-empiricism-1951.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
