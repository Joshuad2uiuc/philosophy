# Mackie and Walton · The logical problem of evil

Must a good agent prevent each harm it can prevent, even when avoiding one makes another unavoidable?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/ProblemOfEvil/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/ProblemOfEvil/Readings.lean) · [Comparison](../../../Philosophy/Arguments/ProblemOfEvil/Comparison.lean) · [Revision](../../../Philosophy/Arguments/ProblemOfEvil.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Prevention of each evil](readings/original.json) | A contradiction follows. At least one bad thing exists and no bad thing exists. | [`Walton.contradiction`](results/original-walton-contradiction.json) |
| [A cost of prevention](readings/contrast.json) | Walton’s rule (7) fails. The agent is good and omnipotent, every harm can be avoided separately, and preventing all actual harms would leave no actual harm. The agent prevents the second harm and the first occurs. No way of combining plans always retains everything either plan avoids. | [`Choice.countermodel`](results/contrast-choice-countermodel.json) |

## Alternative assumptions

* [Does avoiding each harm have to introduce an equally severe harm when goods stay fixed?](readings/alternatives.json)
* [Can a creator prevent a single wrong merely because the person could freely choose well?](readings/boundary.json)

## Related arguments

What must prevention mean for Walton to infer that no evil occurs, and can that same sense govern the demand on a good agent?

* [Try · Can step 4 be obtained and step 5 excluded?](readings/exchange-try.json)
* [Outcome · Does the bridge hold while distinguishing an idle agent from one whose catch prevents a break?](readings/exchange-outcome.json)
* [But for · Does requiring a difference exclude idle credit yet retain the first catch before a reserve?](readings/exchange-but-for.json)
* [Interception · Credited catches exclude actual damage even when a backup would also suffice.](readings/exchange-interception.json)
* [Revised · Derive step 4 on actual events and the contradiction with an actual evil. Test whether step 1 on candidates remains satisfied.](readings/exchange-revised.json)
* [Import · ¬∃y, By ∧ Fy.](readings/exchange-import.json)
* [Correct · ¬∃y, By ∧ Fy.](readings/exchange-correct.json)

## Comparing interpretations

A good, knowledgeable agent must prevent the target harm when prevention has no qualifying cost.

Yes means all defensible feasible plans avoid A. No means at least one admissible plan contains A. An empty set of defensible plans invalidates the test for that reading. Every case offers A of severity 5 and one alternative. Unspecified goods are absent. When different goods are shown, each plan offers its own package only. In the network cases A is the sole target within Martin's named finite scope, the agent can carry out both plans and prevention succeeds.

| Case | Claim to test | [Unqualified prevention](readings/comparison-unqualified-prevention.json) | [Protection of particular goods](readings/comparison-protection-of-particular-goods.json) | [Strict improvement](readings/comparison-strict-improvement.json) | [Adequate replacement](readings/comparison-adequate-replacement.json) |
| --- | --- | --- | --- | --- | --- |
| A alone or no harm. | The agent prevents A. | [yes](results/comparison-unqualified-prevention-raw.json) | [yes](results/comparison-protection-of-particular-goods-rowe.json) | [yes](results/comparison-strict-improvement-revise.json) | [yes](results/comparison-adequate-replacement-revise.json) |
| A alone or B alone of severity 6. | The agent prevents A. | [invalid](results/comparison-unqualified-prevention-raw.json) | [no](results/comparison-protection-of-particular-goods-rowe.json) | [no](results/comparison-strict-improvement-revise.json) | [no](results/comparison-adequate-replacement-revise.json) |
| A alone or B alone of severity 3. | The agent prevents A. | [invalid](results/comparison-unqualified-prevention-raw.json) | [yes](results/comparison-protection-of-particular-goods-rowe.json) | [yes](results/comparison-strict-improvement-revise.json) | [yes](results/comparison-adequate-replacement-revise.json) |
| A with good of rank 8 or no harm and no good. | The agent prevents A. | [yes](results/comparison-unqualified-prevention-raw.json) | [no](results/comparison-protection-of-particular-goods-rowe.json) | [no](results/comparison-strict-improvement-revise.json) | [no](results/comparison-adequate-replacement-revise.json) |
| A with a package of rank 8 or no harm with a distinct better package of rank 9. | The agent prevents A. | [yes](results/comparison-unqualified-prevention-raw.json) | [no](results/comparison-protection-of-particular-goods-rowe.json) | [yes](results/comparison-strict-improvement-revise.json) | [yes](results/comparison-adequate-replacement-revise.json) |
| A with a good of rank 8 or no harm with a different good of rank 8. | The agent prevents A. | [yes](results/comparison-unqualified-prevention-raw.json) | [no](results/comparison-protection-of-particular-goods-rowe.json) | [no](results/comparison-strict-improvement-revise.json) | [yes](results/comparison-adequate-replacement-revise.json) |
| Martin's restricted target A with good 8, or no harm and no good. | The agent prevents every finite target. | [yes](results/comparison-unqualified-prevention-return-to-scope.json) | [no](results/comparison-protection-of-particular-goods-return-to-scope.json) | [no](results/comparison-strict-improvement-return-to-scope.json) | [no](results/comparison-adequate-replacement-return-to-scope.json) |
| Martin's restricted target A with package 8, or no harm with better package 9. | The agent prevents every finite target. | [yes](results/comparison-unqualified-prevention-return-to-scope.json) | [no](results/comparison-protection-of-particular-goods-return-to-scope.json) | [yes](results/comparison-strict-improvement-return-to-scope.json) | [yes](results/comparison-adequate-replacement-return-to-scope.json) |

## Revisiting the inference

**Common ground** — Keep the requirement to prevent a harm whenever a feasible switch leaves no comparable evil and sacrifices no irreplaceable greater good. Compare equally adequate replacement with strictly better replacement.

**Assumption under review** — Withdraw the assumption that two packages of the same rank meet the same need independently of who receives them.

| Case | Claim to test | [Adequate replacement](readings/revision-adequate-replacement.json) | [Strict improvement](readings/revision-strict-improvement.json) | [Same beneficiary](readings/revision-same-beneficiary.json) |
| --- | --- | --- | --- | --- |
| The only plans are A of severity 5 with a positive benefit of rank 8 for another person, or no harm with a distinct benefit of rank 8 for the same other person. The potential sufferer consents. No benefit is conveyed to the sufferer in either plan. | The stated test requires prevention of A. | [yes](results/revision-adequate-replacement-adequate.json) | [no](results/revision-strict-improvement-demanding.json) | [yes](results/revision-same-beneficiary-different.json) |
| Change only the first recipient. A now yields the consenting sufferer a personal benefit of rank 8. The harmless plan still confers its rank 8 benefit on the other person. No other alternative or benefit is available. | The stated test requires prevention of A. | [yes](results/revision-adequate-replacement-adequate.json) | [no](results/revision-strict-improvement-demanding.json) | [no](results/revision-same-beneficiary-different.json) |

[Proposed reading](readings/reconsideration.json) — Apply adequate replacement to the sufferer’s eligible benefit. Distinguish doing this person good with consent from averting a greater injury to this person.

An outsider’s gain cannot supply the missing excuse or replace an eligible personal benefit. The two probes separate even though all ranks stay fixed.

**Limit** — Two plans and one target. Consent is given as input. The projected ranks ignore effects on others when assessing this particular excuse.

**Proofs** — [`boundary`](results/reconsideration-boundary.json) · [`original`](results/reconsideration-original.json)

## Sources

* [Alvin Plantinga, God and Other Minds](../../sources/alvin-plantinga-god-and-other-minds.json)
* [Alvin Plantinga, God, Freedom, and Evil](../../sources/alvin-plantinga-god-freedom-and-evil.json)
* [Alvin Plantinga, The Nature of Necessity](../../sources/alvin-plantinga-the-nature-of-necessity.json)
* [Douglas Walton, The Formalities of Evil, Crítica 8(22), 1976](../../sources/douglas-walton-the-formalities-of-evil-critica-8-22-1976.json)
* [Eleonore Stump, Wandering in Darkness](../../sources/eleonore-stump-wandering-in-darkness.json)
* [J. L. Mackie, Evil and Omnipotence, 1955](../../sources/j-l-mackie-evil-and-omnipotence-1955.json)
* [John Collins, Preemptive Prevention](../../sources/john-collins-preemptive-prevention.json)
* [Joshua Cockayne, The Dark Knight of the Soul](../../sources/joshua-cockayne-the-dark-knight-of-the-soul.json)
* [Michael Martin, correction to The Formalities of Evil and a Finite God, 1978](../../sources/michael-martin-correction-to-the-formalities-of-evil-and-a-finite-god-1978.json)
* [Michael Martin, The Formalities of Evil and a Finite God, 1977](../../sources/michael-martin-the-formalities-of-evil-and-a-finite-god-1977.json)
* [Paul Draper, review of Eleonore Stump, Wandering in Darkness, Notre Dame Philosophical Reviews](../../sources/paul-draper-review-of-eleonore-stump-wandering-in-darkness-notre-dame-philosophical.json)
* [William L. Rowe, The Problem of Evil and Some Varieties of Atheism, 1979](../../sources/william-l-rowe-the-problem-of-evil-and-some-varieties-of-atheism-1979.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
