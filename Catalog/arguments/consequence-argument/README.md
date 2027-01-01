# Van Inwagen · The consequence argument

If no one can guarantee a different past or guarantee different laws, can someone still guarantee a different outcome?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/ConsequenceArgument/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/ConsequenceArgument/Readings.lean) · [Comparison](../../../Philosophy/Arguments/ConsequenceArgument/Comparison.lean) · [Revision](../../../Philosophy/Arguments/ConsequenceArgument.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Inescapability](readings/original.json) | The target proposition p is beyond anyone’s control. | [`seven_lines`](results/original-seven-lines.json) |
| [No power to force falsity](readings/contrast.json) | At every history the actual past and laws together determine every actual truth, including the outcome. The conditional that the past implies that the laws imply the outcome holds necessarily and is fixed. The past, the conditional from laws to outcome and the laws are each fixed. The outcome is not fixed. | [`Switch.last_step_fails`](results/contrast-switch-last-step-fails.json) |

## Alternative assumptions

* [Must each act settle either the past or the laws for their consequences to be beyond anyone’s control?](readings/alternatives.json)
* [If every available way of raising a hand involves an earlier violation, can the person therefore break a law?](readings/boundary.json)

## Related arguments

Can Gustafsson’s mixed transfer use van Inwagen’s revised fixedness as its strong premise?

* [Weak · NP by weak Beta twice.](readings/exchange-weak.json)
* [Sender · Nq follows if one of p, p → q holds strongly and the other weakly.](readings/exchange-sender.json)
* [Strong · NP by mixed transfer with the weak premise first.](readings/exchange-strong.json)
* [Exact · NP by mixed transfer for an arbitrary entailed P.](readings/exchange-exact.json)
* [Refine · Both mixed rules and hence NP for arbitrary entailed P.](readings/exchange-refine.json)
* [Whole · NP for every actual P.](readings/exchange-whole.json)

## Comparing interpretations

Contingency does not by itself put it within someone’s power to act so that the actual laws would be false.

An action can render the actual law statement false if the agent has at least one presently available way of acting all of whose results falsify that statement. Assume the remote past fixed and the actual laws and past jointly sufficient for all actual truths. No means that the inference need not hold.

| Case | Claim to test | [Challenge to strong fixity](readings/comparison-challenge-to-strong-fixity.json) | [Challenge to weak fixity](readings/comparison-challenge-to-weak-fixity.json) | [Incompatible performance](readings/comparison-incompatible-performance.json) |
| --- | --- | --- | --- | --- |
| Only one act is available and all its results preserve the actual laws. | An act could render the actual statement of laws false. | [no](results/comparison-challenge-to-strong-fixity-first.json) | [no](results/comparison-challenge-to-weak-fixity-second.json) | [no](results/comparison-incompatible-performance-third.json) |
| The sole act is eating toast. It allows both the actual history and a history with different laws. | An act could render the actual statement of laws false. | [yes](results/comparison-challenge-to-strong-fixity-first.json) | [no](results/comparison-challenge-to-weak-fixity-second.json) | [no](results/comparison-incompatible-performance-third.json) |
| Fred has an available action guaranteeing a different breakfast from his actual toast. | An act could render the actual statement of laws false. | [yes](results/comparison-challenge-to-strong-fixity-first.json) | [yes](results/comparison-challenge-to-weak-fixity-second.json) | [yes](results/comparison-incompatible-performance-third.json) |
| Either of two actions can result in toast under the actual laws or in skipping under different laws. Each leaves both results open. | An act could render the actual statement of laws false. | [yes](results/comparison-challenge-to-strong-fixity-first.json) | [no](results/comparison-challenge-to-weak-fixity-second.json) | [no](results/comparison-incompatible-performance-third.json) |
| A guaranteed difference in laws is available. Every available action still guarantees toast. | A different breakfast can be secured. | [no](results/comparison-challenge-to-strong-fixity-first.json) | [no](results/comparison-challenge-to-weak-fixity-second.json) | [no](results/comparison-incompatible-performance-third.json) |
| Skipping requires a favorable condition which did not obtain. Toast is the only remaining act and preserves the actual laws. | An act could render the actual statement of laws false. | [no](results/comparison-challenge-to-strong-fixity-first.json) | [no](results/comparison-challenge-to-weak-fixity-second.json) | [no](results/comparison-incompatible-performance-third.json) |
| The required condition did obtain and enables a way to guarantee skipping. | An act could render the actual statement of laws false. | [yes](results/comparison-challenge-to-strong-fixity-first.json) | [yes](results/comparison-challenge-to-weak-fixity-second.json) | [yes](results/comparison-incompatible-performance-third.json) |

## Revisiting the inference

**Common ground** — Assess a contrary performance through outcomes of an available effort, holding fixed the stated circumstances.

**Assumption under review** — Having a relevant ability is settled entirely by one possible success or by guaranteed success.

| Case | Claim to test | [Challenge to strong fixity](readings/revision-challenge-to-strong-fixity.json) | [Challenge to weak fixity](readings/revision-challenge-to-weak-fixity.json) | [Reliable attempt](readings/revision-reliable-attempt.json) |
| --- | --- | --- | --- | --- |
| A golfer aims and misses in adverse wind. Of 100 relevant intended attempts, all 90 calm attempts and one of ten windy attempts succeed. Use a strict majority reliability standard. | The golfer can hole the putt in this practice with wind varied. | [yes](results/revision-challenge-to-strong-fixity-inherited.json) | [no](results/revision-challenge-to-weak-fixity-inherited.json) | [yes](results/revision-reliable-attempt-putt.json) |
| Same effort, actual miss and reliability standard. Keep the adverse wind fixed. Only the ten windy attempts count, one successful. | The golfer retains this reliable ability with that wind held fixed. | [yes](results/revision-challenge-to-strong-fixity-inherited.json) | [no](results/revision-challenge-to-weak-fixity-inherited.json) | [no](results/revision-reliable-attempt-putt.json) |

[Proposed reading](readings/reconsideration.json) — Evaluate an intended effort against its relevant distribution for claims about reliable ability.

Wind matters. Unrestricted Beta may fail even though a shared past and weighted law fixity still suffice under determination.

**Limit** — The numerical standard and cases are illustrative. A reliable sporting ability supplies no control over laws.

**Proofs** — [`inherited`](results/reconsideration-inherited.json) · [`old_panel`](results/reconsideration-old-panel.json)

## Sources

* [David Lewis, Are We Free to Break the Laws?, 1981](../../sources/david-lewis-are-we-free-to-break-the-laws-1981.json)
* [Helen Beebee and Alfred Mele, Humean Compatibilism](../../sources/helen-beebee-and-alfred-mele-humean-compatibilism.json)
* [Johan E. Gustafsson, A Strengthening of the Consequence Argument for Incompatibilism](../../sources/johan-e-gustafsson-a-strengthening-of-the-consequence-argument-for-incompatibilism.json)
* [Lynne Rudder Baker, The Irrelevance of the Consequence Argument](../../sources/lynne-rudder-baker-the-irrelevance-of-the-consequence-argument.json)
* [Pedro Merlussi, Revisiting McKay and Johnson’s Counterexample to (β), 2021 preprint](../../sources/pedro-merlussi-revisiting-mckay-and-johnsons-counterexample-to-2021-preprint.json)
* [Peter van Inwagen, Free Will Remains a Mystery, 2000](../../sources/peter-van-inwagen-free-will-remains-a-mystery-2000.json)
* [Peter van Inwagen, The Incompatibility of Free Will and Determinism](../../sources/peter-van-inwagen-the-incompatibility-of-free-will-and-determinism.json)
* [Romy Jaster, Agents’ Abilities](../../sources/romy-jaster-agents-abilities.json)
* [Thomas J. McKay and David Johnson, A Reconsideration of an Argument Against Compatibilism, 1996](../../sources/thomas-j-mckay-and-david-johnson-a-reconsideration-of-an-argument-against.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
