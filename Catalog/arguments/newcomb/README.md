# Newcomb and Nozick · One box or two?

Does a predictor’s success tell me what I would gain by changing my choice of boxes?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Newcomb/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Newcomb/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Newcomb/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Newcomb.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The deposit stays fixed](readings/original.json) | Two populations reproduce the same observed table. In one, assigning everyone the opaque box alone yields a strictly higher weighted total payoff than assigning everyone both boxes. In the other, assigning everyone both boxes yields a strictly higher weighted total payoff. | [`observational_ambiguity`](results/original-observational-ambiguity.json) |
| [What the choice predicts](readings/contrast.json) | Two samples have equal size and equal numbers of correct predictions. Taking just the opaque box earns more on average in the first sample, and taking both earns more in the second. | [`accuracy_insufficient`](results/contrast-accuracy-insufficient.json) |

## Alternative assumptions

* [How much policy dependence reverses the fixed-deposit advantage of both boxes?](readings/alternatives.json)
* [How much do successful forecasts after a change of choice tell us about the two boxes?](readings/boundary.json)

## Related arguments

When does learning the basis of a prediction remove the conflict between conditioning and dominance?

* [Paternal · Can the act with lower utility in both states have a higher conditional average?](readings/exchange-paternal.json)
* [Pooled · Can a pooled advantage for one box coexist with a statewise bonus, and can an apparent analogy fail when the stakes change?](readings/exchange-pooled.json)
* [Observed · Does observing an informative signal remove the evidential case for taking one?](readings/exchange-observed.json)
* [Informed · Does a signal that screens off further evidence reconcile the rankings?](readings/exchange-informed.json)
* [Causal · Can supported observational agreement alone license the fixed-deposit comparison?](readings/exchange-causal.json)
* [Motive · What additional evidence can an action supply when its basis is already known?](readings/exchange-motive.json)

## Comparing interpretations

Does the specified move or plan strictly improve expected receipts over the alternative?

The large box may hold 1,000,000. The other gives 1,000. Use linear money. For a free final choice, vary only that act. An earlier binding rule can affect the examination if installed in time. In ordinary play the prediction matches the targeted output 99 times in 100, with the remaining predictions reversed. When boxes are transparent the target is what one would do if full. An implemented binding plan leaves no further decision.

| Case | Claim to test | [Act after examination](readings/comparison-act-after-examination.json) | [Predicted response](readings/comparison-predicted-response.json) | [Conditional evidence](readings/comparison-conditional-evidence.json) |
| --- | --- | --- | --- | --- |
| Opaque game, free final act. Examination already occurred and modeled your decision rule. | Choosing only the opaque box is better now. | [no](results/comparison-act-after-examination-free.json) | [yes](results/comparison-predicted-response-free.json) | [yes](results/comparison-conditional-evidence-free.json) |
| Before examination install a binding one-box rule for ordinary opaque play, compared with installing a two-box rule. Predictor reads the rule. | Binding to one is better. | [yes](results/comparison-act-after-examination-pre.json) | [yes](results/comparison-predicted-response-pre.json) | [yes](results/comparison-conditional-evidence-pre.json) |
| The forecast predates birth. A new mechanical switch, unrelated to the rule modeled in that forecast, can now force either act in opaque play. | Setting it to one is better. | [no](results/comparison-act-after-examination-fixed-box.json) | [no](results/comparison-predicted-response-fixed-box.json) | [no](results/comparison-conditional-evidence-fixed-box.json) |
| Transparent ordinary game. Free choice, both boxes visibly contain money. The forecast modeled your response to seeing the large one full. | Leaving the small box is better now. | [no](results/comparison-act-after-examination-full-choice.json) | [yes](results/comparison-predicted-response-full-choice.json) | [no](results/comparison-conditional-evidence-full-choice.json) |
| Same transparent game, free choice, large box visibly empty. | Taking both is better. | [yes](results/comparison-act-after-examination-empty-choice.json) | [yes](results/comparison-predicted-response-empty-choice.json) | [yes](results/comparison-conditional-evidence-empty-choice.json) |
| Before examination the transparent ordinary forecast will read your full-box response. Compare one if full and both if empty against always taking only the large box. | The conditional policy is better. | [yes](results/comparison-act-after-examination-adjust.json) | [yes](results/comparison-predicted-response-adjust.json) | [yes](results/comparison-conditional-evidence-adjust.json) |
| Before examination, either ordinary opaque play or Schwarz’s Revenge, type weights unspecified. In Revenge take both either way. The predictor forecasts the ordinary disposition with the same accuracy but rewards predicted ordinary two-boxing. | Binding to ordinary one-boxing is better whatever the type weights. | [no](results/comparison-act-after-examination-games.json) | [no](results/comparison-predicted-response-games.json) | [no](results/comparison-conditional-evidence-games.json) |
| Same choice of binding ordinary disposition. Three chances of ordinary play for each chance of Revenge. | Binding to ordinary one-boxing is better. | [yes](results/comparison-act-after-examination-games.json) | [yes](results/comparison-predicted-response-games.json) | [yes](results/comparison-conditional-evidence-games.json) |

## Revisiting the inference

**Common ground** — Compare the deposit under changes the examination can detect. Hold it fixed under a free later change of act.

**Assumption under review** — The predictor always classifies the eventual act into exactly two categories.

| Case | Claim to test | [Predicted response](readings/revision-predicted-response.json) | [Conditional evidence](readings/revision-conditional-evidence.json) | [Fixed contents](readings/revision-fixed-contents.json) | [Predicted procedure](readings/revision-predicted-procedure.json) |
| --- | --- | --- | --- | --- | --- |
| An external lottery supplies either pure binding type equally before examination. Pure types are predicted correctly 99 times in 100. The player makes no random choice. | This prospect yields more on average than the pure rule taking both boxes. | [yes](results/revision-predicted-response-old.json) | [yes](results/revision-conditional-evidence-old.json) | [no](results/revision-fixed-contents-old.json) | [yes](results/revision-predicted-procedure-timing.json) |
| Install a binding plan to toss a fair coin after examination for the same two acts. The predictor recognizes this procedure 99 times in 100, predicting one box otherwise. | This prospect yields more on average than the pure rule taking both boxes. | [yes](results/revision-predicted-response-old.json) | [yes](results/revision-conditional-evidence-old.json) | [no](results/revision-fixed-contents-old.json) | [no](results/revision-predicted-procedure-timing.json) |

[Proposed reading](readings/reconsideration.json) — Identify the procedure that the examination can recognize before assigning a payoff to random conduct.

The externally assigned rule averages $500,500. The recognized plan to toss averages at most $10,500 under the stipulated recognition rate. The pure two-box rule averages $11,000.

**Limit** — Accuracy and type assignment are assumptions. An external assignment becomes a different case if the examination treats it as deliberate randomization.

**Proofs** — [`returns`](results/reconsideration-returns.json)

## Sources

* [Christopher J. G. Meacham, Binding and Its Consequences (2010)](../../sources/christopher-j-g-meacham-binding-and-its-consequences-2010.json)
* [Christopher Meacham, Binding and Its Consequences](../../sources/christopher-meacham-binding-and-its-consequences.json)
* [Eliezer Yudkowsky and Nate Soares, Functional Decision Theory (2017)](../../sources/eliezer-yudkowsky-and-nate-soares-functional-decision-theory-2017.json)
* [Robert Nozick, Newcomb’s Problem and Two Principles of Choice (1969)](../../sources/robert-nozick-newcombs-problem-and-two-principles-of-choice-1969.json)
* [Wolfgang Schwarz, Binding and Pre-emptive Binding in Newcomb’s Problem (2022)](../../sources/wolfgang-schwarz-binding-and-pre-emptive-binding-in-newcombs-problem-2022.json)
* [Wolfgang Spohn, Reversing 30 Years of Discussion](../../sources/wolfgang-spohn-reversing-30-years-of-discussion.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
