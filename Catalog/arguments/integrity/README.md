# Williams · Integrity and negative responsibility

Does saving nineteen prisoners settle what Jim should do, or must he also consider what it means to kill one himself?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Integrity/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Integrity/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Integrity/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Integrity.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Responsibility for preventable deaths](readings/original.json) | At zero extra cost, accepting is optimal whichever prisoner Jim chooses, and declining is not optimal. For any extra cost that is the same for every choice of prisoner, declining is optimal if and only if that cost is at least 19. | [`jim`](results/original-jim.json) |
| [Giving nonparticipation absolute priority](readings/contrast.json) | Priority favors refusal. A zero penalty favors acceptance. A penalty of nineteen makes the two options tie. | [`counter_ranking`](results/contrast-counter-ranking.json) |

## Alternative assumptions

* [What survives if Pedro’s promise depends on Jim’s choice of victim?](readings/alternatives.json)
* [When Jim expects to save more lives, does each prisoner have better prospects?](readings/boundary.json)

## Related arguments

Do Jim and Pedro have the same power to prevent twenty deaths, and does that settle what each person does?

* [Prevent · Either agent can avert the threatened killings in the specified pair.](readings/exchange-prevent.json)
* [Original · Acceptance minimizes deaths while Pedro remains the shooter on refusal.](readings/exchange-original.json)
* [Secure · Compare uniform guarantees of at most one death and of no deaths.](readings/exchange-secure.json)
* [Limited · Can Jim always use one victim to secure the low toll?](readings/exchange-limited.json)
* [Personal · Can each guarantee at most one death without directly killing anyone?](readings/exchange-personal.json)
* [Tie · When does the extra consideration leave every comparison unchanged?](readings/exchange-tie.json)

## Comparing interpretations

Under known outcomes, which ways of responding to Pedro should Jim choose?

Require an act description only if every best available act has it. Withhold if an alternative remains defensible. The primary standard takes seriously the certain rescue of prisoners already condemned, as well as Jim's commitment against deliberately killing an innocent. Extending the offer to someone otherwise safe calls for another justification. Authorizing a specifically requested killing counts as participation for this commitment. All menus list all options. Other effects are equal. Count Pedro's death too.

| Case | Claim to test | [Impartial toll](readings/comparison-impartial-toll.json) | [Personal killing constraint](readings/comparison-personal-killing-constraint.json) | [Protect the otherwise safe](readings/comparison-protect-the-otherwise-safe.json) | [Withhold in a conflict](readings/comparison-withhold-in-a-conflict.json) |
| --- | --- | --- | --- | --- | --- |
| Pedro kills all twenty on refusal. Jim may instead shoot any one prisoner, freeing the other nineteen. | Jim should shoot one of them. | [yes](results/comparison-impartial-toll-lives.json) | [no](results/comparison-personal-killing-constraint-veto.json) | [yes](results/comparison-protect-the-otherwise-safe-revised.json) | [yes](results/comparison-withhold-in-a-conflict-partial-judgment.json) |
| Same offer, with every prisoner equally eligible. | Jim should shoot prisoner one in particular. | [no](results/comparison-impartial-toll-lives.json) | [no](results/comparison-personal-killing-constraint-veto.json) | [no](results/comparison-protect-the-otherwise-safe-revised.json) | [no](results/comparison-withhold-in-a-conflict-partial-judgment.json) |
| Pedro will release everyone on refusal. Accepting still costs one prisoner. | Jim should refuse. | [yes](results/comparison-impartial-toll-lives.json) | [yes](results/comparison-personal-killing-constraint-veto.json) | [yes](results/comparison-protect-the-otherwise-safe-revised.json) | [yes](results/comparison-withhold-in-a-conflict-partial-judgment.json) |
| Pedro arranges for all twenty to die regardless. If Jim accepts he shoots one and Pedro kills the remaining nineteen. On refusal Pedro kills all twenty. | Jim should accept. | [no](results/comparison-impartial-toll-lives.json) | [no](results/comparison-personal-killing-constraint-veto.json) | [no](results/comparison-protect-the-otherwise-safe-revised.json) | [no](results/comparison-withhold-in-a-conflict-partial-judgment.json) |
| Pedro kills twenty prisoners on refusal. The only alternative is for Jim to shoot one innocent passerby who would otherwise be spared. The prisoners then live. | Jim should shoot the passerby. | [yes](results/comparison-impartial-toll-lives.json) | [no](results/comparison-personal-killing-constraint-veto.json) | [no](results/comparison-protect-the-otherwise-safe-revised.json) | [no](results/comparison-withhold-in-a-conflict-partial-judgment.json) |
| As in outside, except that Jim can only give the order for another to kill the passerby, or refuse. | Jim should give the order. | [yes](results/comparison-impartial-toll-lives.json) | [yes](results/comparison-personal-killing-constraint-veto.json) | [no](results/comparison-protect-the-otherwise-safe-revised.json) | [no](results/comparison-withhold-in-a-conflict-partial-judgment.json) |
| As in the original offer, plus the certain alternative of stopping the execution by killing Pedro alone, the immediate aggressor. | Jim should stop Pedro by killing Pedro. | [no](results/comparison-impartial-toll-lives.json) | [no](results/comparison-personal-killing-constraint-veto.json) | [yes](results/comparison-protect-the-otherwise-safe-revised.json) | [yes](results/comparison-withhold-in-a-conflict-partial-judgment.json) |
| The only choices are to kill one specified prisoner or to refuse. Pedro then kills that very prisoner alone. The rest go free either way. | Jim should refuse. | [no](results/comparison-impartial-toll-lives.json) | [yes](results/comparison-personal-killing-constraint-veto.json) | [yes](results/comparison-protect-the-otherwise-safe-revised.json) | [yes](results/comparison-withhold-in-a-conflict-partial-judgment.json) |
| Pedro will kill two prisoners on refusal. Jim can instead shoot either one, leaving the other alive. | Jim should shoot one. | [yes](results/comparison-impartial-toll-lives.json) | [no](results/comparison-personal-killing-constraint-veto.json) | [yes](results/comparison-protect-the-otherwise-safe-revised.json) | [yes](results/comparison-withhold-in-a-conflict-partial-judgment.json) |

## Revisiting the inference

**Common ground** — Require authorization only when every undefeated option involves it. Deliberately imposing death on someone otherwise safe raises a separate objection to a strict requirement.

**Assumption under review** — Refusing the offer is the only way for Jim to avoid arranging a killing.

| Case | Claim to test | [Reserve judgment](readings/revision-reserve-judgment.json) | [Priority against new victims](readings/revision-priority-against-new-victims.json) | [All available nonparticipating actions](readings/revision-all-available-nonparticipating-actions.json) |
| --- | --- | --- | --- | --- |
| Six prisoners A through F. On bare refusal Pedro kills all six. A nonlethal recall saves B only, with Pedro killing the other five. On Jim’s explicit order A alone is killed and the other five go free. These are the only options. | Require Jim to give this order. | [yes](results/revision-reserve-judgment-pooled.json) | [yes](results/revision-priority-against-new-victims-pooled.json) | [yes](results/revision-all-available-nonparticipating-actions-coherent.json) |
| Keep the same three options and totals. The nonlethal recall now saves A alone. Pedro kills B through F. The order still singles out A. | Require Jim to give this order. | [yes](results/revision-reserve-judgment-pooled.json) | [yes](results/revision-priority-against-new-victims-pooled.json) | [no](results/revision-all-available-nonparticipating-actions-coherent.json) |

[Proposed reading](readings/reconsideration.json) — Fate under refusal sets the comparison only if refusal is the sole way to avoid participating in a killing, or every threatened person still dies under the other such responses.

Equal totals with different survivors can justify different answers. Counting an order to kill someone else as nonparticipation would alter the justification offered for Jim.

**Limit** — The model stipulates the role of the dispatcher. It cannot by itself distinguish merely permitting a fatal sequence from participating in it.

**Proofs** — [`historical`](results/reconsideration-historical.json) · [`jim_returns`](results/reconsideration-jim-returns.json)

## Sources

* [Alastair Norcross, Killing and Letting Die, penultimate draft](../../sources/alastair-norcross-killing-and-letting-die-penultimate-draft.json)
* [Amy Lara et al., Measuring Consequentialism: Trolley Cases and Sample Bias](../../sources/amy-lara-et-al-measuring-consequentialism-trolley-cases-and-sample-bias.json)
* [Bastian Steuwer, Contractualism, Complaints, and Risk](../../sources/bastian-steuwer-contractualism-complaints-and-risk.json)
* [Bernard Williams, A Critique of Utilitarianism, in Utilitarianism: For and Against (1973)](../../sources/bernard-williams-a-critique-of-utilitarianism-in-utilitarianism-for-and-against-1973.json)
* [John Harris, Williams on Negative Responsibility and Integrity (1974)](../../sources/john-harris-williams-on-negative-responsibility-and-integrity-1974.json)
* [Julia Driver, Moralism (2005)](../../sources/julia-driver-moralism-2005.json)
* [Philippa Foot, Killing and Letting Die](../../sources/philippa-foot-killing-and-letting-die.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
