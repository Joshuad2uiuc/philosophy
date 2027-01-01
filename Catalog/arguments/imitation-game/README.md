# Turing · The imitation game

Must a machine be hard to identify, or is it enough to fool the judge as often as a human imitator does?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/ImitationGame/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/ImitationGame/Readings.lean) · [Comparison](../../../Philosophy/Arguments/ImitationGame/Comparison.lean) · [Revision](../../../Philosophy/Arguments/ImitationGame.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Direct identification](readings/original.json) | At any question limit n, no judge can outscore always guessing the first list if and only if every transcript of up to n questions and answers can be produced by equally many entries from each list. | [`interrogation_criterion`](results/original-interrogation-criterion.json) |
| [Comparison with a human imitator](readings/contrast.json) | Adding a hidden turn counter preserves every judge’s score. No judge asking at most one question gets more than four right. A two-question judge gets all eight right, so the bound fails at depth two. | [`role_parity_yet_identifiable`](results/contrast-role-parity-yet-identifiable.json) |

## Alternative assumptions

* [Do matching reply frequencies and matching response times prevent identification?](readings/alternatives.json)
* [If every judge scores equally in the two imitation games, could a judge still tell which game is being played?](readings/boundary.json)

## Related arguments

When does matching a human imitator against the same helper prevent a judge from picking out a machine beside a human?

* [Substitution · m and h agree on every bounded local transcript.](readings/exchange-substitution.json)
* [Independent · Every bounded direct judge scores at most half.](readings/exchange-independent.json)
* [Dependent · Every bounded judge still scores at most half.](readings/exchange-dependent.json)
* [Selected · Every such panel has direct accuracy at most 70 percent.](readings/exchange-selected.json)

## Comparing interpretations

Does a record of judgments establish a correct identification rate at most 70% under the direct two-player test?

Trials at five minutes are equally weighted. M means marked machine, H means marked human and U means unsure. In each pair the actual machine's mark comes first. A complete verdict assigns exactly one of each role. Keep every definite judgment. Say yes if a nonempty record admits completions and every completion gives accuracy at most 70%. This tests the recorded panel alone. A negative judgment withholds the inference, including when the threshold could still be met.

| Case | Claim to test | [Both marks right](readings/comparison-both-marks-right.json) | [Forced fair guess](readings/comparison-forced-fair-guess.json) | [Machine recognized](readings/comparison-machine-recognized.json) | [All completions](readings/comparison-all-completions.json) |
| --- | --- | --- | --- | --- | --- |
| 7 MH, 3 HM. | The numerical criterion is met. | [yes](results/comparison-both-marks-right-both.json) | [yes](results/comparison-forced-fair-guess-forced.json) | [yes](results/comparison-machine-recognized-published.json) | [yes](results/comparison-all-completions-revised.json) |
| 8 MH, 2 HM. | The numerical criterion is met. | [no](results/comparison-both-marks-right-both.json) | [no](results/comparison-forced-fair-guess-forced.json) | [no](results/comparison-machine-recognized-published.json) | [no](results/comparison-all-completions-revised.json) |
| 6 MH, 2 HM, 2 UU. | The numerical criterion is established. | [yes](results/comparison-both-marks-right-both.json) | [yes](results/comparison-forced-fair-guess-forced.json) | [yes](results/comparison-machine-recognized-published.json) | [no](results/comparison-all-completions-revised.json) |
| 5 MH, 3 HM, 2 UU. | The numerical criterion is established. | [yes](results/comparison-both-marks-right-both.json) | [yes](results/comparison-forced-fair-guess-forced.json) | [yes](results/comparison-machine-recognized-published.json) | [yes](results/comparison-all-completions-revised.json) |
| 7 MH, 3 UH. | The numerical criterion is established. | [yes](results/comparison-both-marks-right-both.json) | [no](results/comparison-forced-fair-guess-forced.json) | [yes](results/comparison-machine-recognized-published.json) | [no](results/comparison-all-completions-revised.json) |
| 7 MH, 3 UM. | The numerical criterion is established. | [yes](results/comparison-both-marks-right-both.json) | [yes](results/comparison-forced-fair-guess-forced.json) | [yes](results/comparison-machine-recognized-published.json) | [yes](results/comparison-all-completions-revised.json) |
| 7 MH, 3 UU after three silent-machine trials. | These results establish the criterion for the machine. | [yes](results/comparison-both-marks-right-both.json) | [no](results/comparison-forced-fair-guess-forced.json) | [yes](results/comparison-machine-recognized-published.json) | [no](results/comparison-all-completions-revised.json) |
| 7 MH, 3 HU. | The numerical criterion is established. | [yes](results/comparison-both-marks-right-both.json) | [yes](results/comparison-forced-fair-guess-forced.json) | [yes](results/comparison-machine-recognized-published.json) | [yes](results/comparison-all-completions-revised.json) |
| 7 MH, 3 MU. | The numerical criterion is established. | [yes](results/comparison-both-marks-right-both.json) | [no](results/comparison-forced-fair-guess-forced.json) | [no](results/comparison-machine-recognized-published.json) | [no](results/comparison-all-completions-revised.json) |

## Revisiting the inference

**Common ground** — Keep the five-minute paired assignment and honor definite marks. Require a nonempty feasible record. A threshold is established only if all admissible completions meet it.

**Assumption under review** — One trial per person makes a uniform draw of rows equivalent to drawing a judge first. Remove that equality.

| Case | Claim to test | [Pooled upper bound](readings/revision-pooled-upper-bound.json) | [Pooled fair guessing](readings/revision-pooled-fair-guessing.json) | [Choose the judge first](readings/revision-choose-the-judge-first.json) |
| --- | --- | --- | --- | --- |
| One interrogator has 7 MH, 2 HM, 1 UU. A second has 2 HM. | Bound accuracy by 70% when sampling a judge uniformly then one of that person's rows uniformly. | [yes](results/revision-pooled-upper-bound-pooled.json) | [yes](results/revision-pooled-fair-guessing-pooled.json) | [yes](results/revision-choose-the-judge-first-grouped.json) |
| One interrogator has 5 MH, 4 HM, 1 UU. A second has 2 MH. | Bound accuracy by 70% under the same sampling rule. | [yes](results/revision-pooled-upper-bound-pooled.json) | [yes](results/revision-pooled-fair-guessing-pooled.json) | [no](results/revision-choose-the-judge-first-grouped.json) |

[Proposed reading](readings/reconsideration.json) — A pooled upper bound describes the uniformly chosen judge when recorded trial counts are equal. With unequal counts, weight the trials within each judge’s sheet first.

The same twelve entries support a bound in one assignment to judges and fail it in another. In the new test, switching to an expectation can still conceal a feasible completion above the threshold.

**Limit** — Paired assignments with independent blanks, two judges in the unequal case. Neither the population chance nor the 1952 unpaired scoring rule is determined.

**Proofs** — [`sharp`](results/reconsideration-sharp.json) · [`same_panel`](results/reconsideration-same-panel.json)

## Sources

* [Alan M. Turing, BBC broadcast discussion of machine intelligence (1952)](../../sources/alan-m-turing-bbc-broadcast-discussion-of-machine-intelligence-1952.json)
* [Alan M. Turing, Computing Machinery and Intelligence (1950)](../../sources/alan-m-turing-computing-machinery-and-intelligence-1950.json)
* [B. Jack Copeland, The Turing Test (2000)](../../sources/b-jack-copeland-the-turing-test-2000.json)
* [Cameron Jones and Benjamin Bergen, Large Language Models Pass the Turing Test (2025 preprint)](../../sources/cameron-jones-and-benjamin-bergen-large-language-models-pass-the-turing-test-2025.json)
* [Gualtiero Piccinini, Turing’s Rules for the Imitation Game](../../sources/gualtiero-piccinini-turings-rules-for-the-imitation-game.json)
* [Kevin Warwick and Huma Shah, Passing the Turing Test Does Not Mean the End of Humanity](../../sources/kevin-warwick-and-huma-shah-passing-the-turing-test-does-not-mean-the-end-of.json)
* [Kevin Warwick and Huma Shah, Taking the Fifth Amendment in Turing’s Imitation Game](../../sources/kevin-warwick-and-huma-shah-taking-the-fifth-amendment-in-turings-imitation-game.json)
* [Saul Traiger, Making the Right Identification in the Turing Test (2000)](../../sources/saul-traiger-making-the-right-identification-in-the-turing-test-2000.json)
* [Susan G. Sterrett, Turing’s Two Tests for Intelligence (2000)](../../sources/susan-g-sterrett-turings-two-tests-for-intelligence-2000.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
