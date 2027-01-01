# Gettier · Justified true belief

Which possibilities must Smith rule out before a justified true conclusion counts as knowledge?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Gettier/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Gettier/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Gettier/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Gettier.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Accidental truth](readings/original.json) | The beliefs ‘The job winner has ten coins’ and ‘Jones owns a Ford or Brown is in Barcelona’ both count as knowledge when the test considers the actual world and all normal worlds matching the observations. Neither counts as knowledge when the test considers every world matching the observations. | [`Access.original_cases`](results/original-access-original-cases.json) |
| [Actuality plus favored cases](readings/contrast.json) | The route counts as knowledge when the test includes just actuality and the normal situations with this signal. It fails when the test includes all situations with this signal. | [`Access.compare`](results/contrast-access-compare.json) |

## Alternative assumptions

* [Can an accurate but unused report that Brown is in Barcelona rescue Smith’s inference from apparent Ford ownership?](readings/alternatives.json)
* [Can Smith’s false Boston disjunction count against his true Barcelona disjunction even if Barcelona stays true nearby?](readings/boundary.json)

## Related arguments

Can the good result of a miscount coexist with Gettier’s verdicts on Smith’s deductions?

* [Exclude · Can a demand for true premises explain the failure of justified true belief as a test for knowledge?](readings/exchange-exclude.json)
* [Copies · When is the sufficiency conclusion safe despite the false count?](readings/exchange-copies.json)
* [Replace · Can existence of a true strict intermediate premise distinguish the two Smith inferences from the handout case?](readings/exchange-replace.json)
* [Secure · Does requiring a safe intermediate eliminate accidental cases? Which conclusions survive changes in access?](readings/exchange-secure.json)
* [Implicit · Can the speaker know an approximate bound independently of the exact premise and rely on it for the final inference?](readings/exchange-implicit.json)

## Comparing interpretations

Does the given route sustain a claim to knowledge?

Grant the true conclusion, belief, initial justification and all stated changes to support. Treat listed threats as exhaustive. Except as specified, there are no extra undermining consequences. Count an undermining truth against knowledge when the positive justification depends on excluding it. An unrelated false belief cannot supply that dependence.

| Case | Claim to test | [True threat](readings/comparison-true-threat.json) | [Justified denial](readings/comparison-justified-denial.json) | [All undermining consequences](readings/comparison-all-undermining-consequences.json) | [Reliance on the denial](readings/comparison-reliance-on-the-denial.json) |
| --- | --- | --- | --- | --- | --- |
| Smith expects Jones to win with ten coins. He has strong grounds against the truth that Jones will lose, which would undermine his sole reason. | Smith knows the winner has ten coins. | [no](results/comparison-true-threat-smith.json) | [no](results/comparison-justified-denial-smith.json) | [no](results/comparison-all-undermining-consequences-smith.json) | [no](results/comparison-reliance-on-the-denial-smith.json) |
| Nonownership undermines Smith’s sole route to (h), and he has strong grounds to deny it. | Smith knows (h). | [no](results/comparison-true-threat-smith.json) | [no](results/comparison-justified-denial-smith.json) | [no](results/comparison-all-undermining-consequences-smith.json) | [no](results/comparison-reliance-on-the-denial-smith.json) |
| Jones owns a Ford, the car evidence is sound, and no true information undermines it. | Smith knows (h). | [yes](results/comparison-true-threat-battery.json) | [yes](results/comparison-justified-denial-battery.json) | [yes](results/comparison-all-undermining-consequences-battery.json) | [yes](results/comparison-reliance-on-the-denial-battery.json) |
| Nogot’s signs of ownership are compelling but misleading. Havit alone owns a Ford. The observer relies solely on Nogot. Nonownership undermines the inference. | The observer knows that a student owns a Ford. | [no](results/comparison-true-threat-battery.json) | [no](results/comparison-justified-denial-battery.json) | [no](results/comparison-all-undermining-consequences-battery.json) | [no](results/comparison-reliance-on-the-denial-battery.json) |
| The observer sees Tom take the book. Only news of the mother’s false story threatens the justification. The observer has no grounds to deny she said it. | The observer knows that Tom took the book. | [no](results/comparison-true-threat-battery.json) | [yes](results/comparison-justified-denial-battery.json) | [yes](results/comparison-all-undermining-consequences-battery.json) | [yes](results/comparison-reliance-on-the-denial-battery.json) |
| In Tom’s case the observer is falsely but justifiably sure that he was born elsewhere than St. Paul. Conjoin the birthplace truth with the report. The combination still undermines his evidence. | The observer knows that Tom took the book. | [no](results/comparison-true-threat-battery.json) | [no](results/comparison-justified-denial-battery.json) | [yes](results/comparison-all-undermining-consequences-battery.json) | [yes](results/comparison-reliance-on-the-denial-battery.json) |
| In Tom’s case a misleading log gives the observer excellent grounds to deny that the mother made a report. He relies solely on his sight of Tom. | The observer knows that Tom took the book. | [no](results/comparison-true-threat-battery.json) | [no](results/comparison-justified-denial-battery.json) | [no](results/comparison-all-undermining-consequences-battery.json) | [yes](results/comparison-reliance-on-the-denial-battery.json) |

## Revisiting the inference

**Common ground** — A complete ground can survive a threat that it does not depend on excluding.

**Assumption under review** — An independently available complete justification is automatically a basis of this belief.

| Case | Claim to test | [Consequences](readings/revision-consequences.json) | [Reliance](readings/revision-reliance.json) | [Independent support](readings/revision-independent-support.json) | [Current support](readings/revision-current-support.json) |
| --- | --- | --- | --- | --- | --- |
| The client is innocent. A mistaken witness report initially convinces the lawyer. He justifiably denies the mix-up. He then uses an independent proof that now also sustains his belief. | Credit knowledge through the proof. | [yes](results/revision-consequences-offered-only.json) | [yes](results/revision-reliance-offered-only.json) | [yes](results/revision-independent-support-hearing.json) | [yes](results/revision-current-support-standby.json) |
| Same facts, report, denial and available sound proof. The lawyer never reasons from that proof and maintains the belief solely because of the report. | Credit knowledge through the proof. | [yes](results/revision-consequences-offered-only.json) | [yes](results/revision-reliance-offered-only.json) | [no](results/revision-independent-support-hearing.json) | [no](results/revision-current-support-standby.json) |

[Proposed reading](readings/reconsideration.json) — Count an independent surviving proof when it sustains belief without the report and figures in maintaining belief now.

A proof held in reserve no longer rescues the defeated report.

**Limit** — Present uptake is separately specified. No general causal analysis follows.

**Proofs** — [`two`](results/reconsideration-two.json) · [`return_to_smith`](results/reconsideration-return-to-smith.json)

## Sources

* [Alvin Goldman, What Is Justified Belief?](../../sources/alvin-goldman-what-is-justified-belief.json)
* [Brian Ball and Michael Blome-Tillmann, Inferential Knowledge, Counter Closure, and Cognition, manuscript](../../sources/brian-ball-and-michael-blome-tillmann-inferential-knowledge-counter-closure-and.json)
* [Brian Ball, Knowledge, Safety, and Questions](../../sources/brian-ball-knowledge-safety-and-questions.json)
* [Duncan Pritchard, In Defence of Modest Anti-Luck Epistemology](../../sources/duncan-pritchard-in-defence-of-modest-anti-luck-epistemology.json)
* [Edmund L. Gettier, Is Justified True Belief Knowledge?, Analysis 23, 1963](../../sources/edmund-l-gettier-is-justified-true-belief-knowledge-analysis-23-1963.json)
* [Keith Korcz, The Epistemic Basing Relation, Stanford Encyclopedia of Philosophy](../../sources/keith-korcz-the-epistemic-basing-relation-stanford-encyclopedia-of-philosophy.json)
* [Keith Lehrer and Thomas Paxson Jr., Knowledge: Undefeated Justified True Belief, in Epistemology: Contemporary Readings](../../sources/keith-lehrer-and-thomas-paxson-jr-knowledge-undefeated-justified-true-belief-in.json)
* [Keith Lehrer, Knowledge](../../sources/keith-lehrer-knowledge.json)
* [Michael Tooley, The Analysis of Knowledge, course notes](../../sources/michael-tooley-the-analysis-of-knowledge-course-notes.json)
* [Paul Égré, Paul Marty and Bryan Renne, Knowledge, Justification, and Adequate Reasons](../../sources/paul-egre-paul-marty-and-bryan-renne-knowledge-justification-and-adequate-reasons.json)
* [Ted A. Warfield, Knowledge from Falsehood, 2005](../../sources/ted-a-warfield-knowledge-from-falsehood-2005.json)
* [Timothy Williamson, A Note on Gettier Cases in Epistemic Logic, 2015](../../sources/timothy-williamson-a-note-on-gettier-cases-in-epistemic-logic-2015.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
