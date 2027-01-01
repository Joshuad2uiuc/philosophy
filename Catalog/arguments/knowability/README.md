# Fitch · The knowability paradox

If every truth is knowable, must every truth be known?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Knowability/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Knowability/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Knowability/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Knowability.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Classical reasoning](readings/original.json) | Every claim true at x is known at x. | [`collapse`](results/original-collapse.json) |
| [Information can grow](readings/contrast.json) | Each state is its own epistemic alternative. For every permitted interpretation and formula, truth implies knowability and implies the double negation of knowledge. Truth does not always imply knowledge. | [`MNN.Three.intuitionistic_separation`](results/contrast-mnn-three-intuitionistic-separation.json) |

## Alternative assumptions

* [Whose ignorance can be known, and does learning a fact alone reveal that it was previously unknown?](readings/alternatives.json)
* [Can a possible inquiry establish that a fact is actually true and actually unknown without identifying the entire actual history?](readings/boundary.json)

## Related arguments

Does excluding the report of one’s ignorance save restricted knowability from Fitch’s argument?

* [Full · Unknown truth entails an unknowable truth and rules out unrestricted knowability.](readings/exchange-full.json)
* [Original · Every truth at x is known there.](readings/exchange-frozen.json)
* [Broad · Every truth at x is known there.](readings/exchange-broad.json)
* [Stories · If p holds at x then ¬¬Kp holds at x.](readings/exchange-stories.json)
* [Moving · Every truth at x is known there.](readings/exchange-moving.json)
* [Partition · Every truth at x is known there.](readings/exchange-partition.json)

## Comparing interpretations

Do these assumptions exclude every history accessible from here in which the specified proposition is known?

Unless varied, p is true and nobody ever knows it in the initial history. The report conjoins p with q, where q denies knowledge of p by anyone at any time in the very history of assessment. Knowledge is factive except where varied. Apply only the stated extraction rules, whenever the report is known at a candidate history. A yes establishes impossibility for the stated proposition. No means that the assumptions admit a candidate. Do not assume transitivity.

| Case | Claim to test | [At the candidate](readings/comparison-at-the-candidate.json) | [Joint extraction](readings/comparison-joint-extraction.json) | [Preserved knowledge](readings/comparison-preserved-knowledge.json) |
| --- | --- | --- | --- | --- |
| Knowing the report entails knowing both parts there. | Exclude knowledge of the report. | [yes](results/comparison-at-the-candidate-direct.json) | [yes](results/comparison-joint-extraction-direct.json) | [yes](results/comparison-preserved-knowledge-direct.json) |
| Only p can be extracted at the very same history. Knowledge of the whole remains factive. | Exclude knowledge of the report. | [yes](results/comparison-at-the-candidate-first.json) | [yes](results/comparison-joint-extraction-first.json) | [yes](results/comparison-preserved-knowledge-first.json) |
| Knowing the report would enable knowledge of p in one history and of q in another. Neither persists. No further relation is required. | Exclude knowledge of the report. | [no](results/comparison-at-the-candidate-apart-works.json) | [no](results/comparison-joint-extraction-apart-works.json) | [no](results/comparison-preserved-knowledge-apart-works.json) |
| Knowing the report would permit knowledge of both parts together in some further history. There may be no direct access to it from the original history. | Exclude knowledge of the report. | [no](results/comparison-at-the-candidate-different-place.json) | [yes](results/comparison-joint-extraction-later.json) | [yes](results/comparison-preserved-knowledge-later.json) |
| As in joint, except that knowing q at the extraction history need not imply q there. Knowledge of the original report remains factive. | Exclude knowledge of the report. | [no](results/comparison-at-the-candidate-loose.json) | [no](results/comparison-joint-extraction-loose.json) | [no](results/comparison-preserved-knowledge-loose.json) |
| The report now says p and that a specified other observer never knows p. Both parts are directly known by its knower. | Exclude knowledge of this modified report. | [no](results/comparison-at-the-candidate-observer.json) | [no](results/comparison-joint-extraction-observer.json) | [no](results/comparison-preserved-knowledge-observer.json) |
| Separate extractions are permitted. There is a further history to which knowledge of each part carries from its respective extraction history. Joint knowledge need not hold at the original candidate. | Exclude knowledge of the report. | [no](results/comparison-at-the-candidate-after-move.json) | [no](results/comparison-joint-extraction-after-move.json) | [yes](results/comparison-preserved-knowledge-pooled.json) |
| Direct extraction holds for the report. A person could discover p without acquiring the report. | Exclude knowledge of p itself. | [no](results/comparison-at-the-candidate-discover.json) | [no](results/comparison-joint-extraction-discover.json) | [no](results/comparison-preserved-knowledge-discover.json) |
| The initial ignorance claim is true. Direct extraction from the report holds. | Infer the existence of a true proposition whose knowledge is impossible from here. | [yes](results/comparison-at-the-candidate-printed.json) | [yes](results/comparison-joint-extraction-printed.json) | [yes](results/comparison-preserved-knowledge-printed.json) |

## Revisiting the inference

**Common ground** — Keep factivity and extraction at the assessed state. Excluding knowledge of a report leaves knowledge of its negation a separate question.

**Assumption under review** — Drop the assumption that ignorance keeps its original evaluation through an information change. For the dynamic application use one observer's current ignorance.

| Case | Claim to test | [Candidate extraction](readings/revision-candidate-extraction.json) | [Combined extraction](readings/revision-combined-extraction.json) | [Public restriction](readings/revision-public-restriction.json) |
| --- | --- | --- | --- | --- |
| Lit and dark are both live. The lamp is lit. Publicly announce that it is lit and the observer is ignorant of this. Restrict to states satisfying the report beforehand. Evaluate the report afresh. | The observer now knows whether that current report is true. | [open](results/revision-candidate-extraction-same-cut.json) | [open](results/revision-combined-extraction-same-cut.json) | [yes](results/revision-public-restriction-updated.json) |
| Same initial alternatives, truthful announcement and restriction. Reassess the present-tense report at the new state. | The observer now knows that the report is true. | [no](results/revision-candidate-extraction-candidate.json) | [no](results/revision-combined-extraction-combined.json) | [no](results/revision-public-restriction-updated.json) |

[Proposed reading](readings/reconsideration.json) — Preserve the conflict inside a single evaluation. Separate the content admitting a state from the report evaluated there after an update.

The truthful announcement makes the current report known false. Registering the earlier report and its lamp fact alone does not settle whether.

**Limit** — One observer and one change. The test of weaker announcements has two states. No inference to the ability of a historical person to remember the update.

**Proofs** — [`static`](results/reconsideration-static.json)

## Sources

* [Edi Pavlović, Fitch’s Paradox and Labeled Natural Deduction System, 2010](../../sources/edi-pavlovic-fitchs-paradox-and-labeled-natural-deduction-system-2010.json)
* [Frederic B. Fitch, A Logical Analysis of Some Value Concepts, 1963](../../sources/frederic-b-fitch-a-logical-analysis-of-some-value-concepts-1963.json)
* [Hans van Ditmarsch, Wiebe van der Hoek and Petar Iliev, Everything Is Knowable](../../sources/hans-van-ditmarsch-wiebe-van-der-hoek-and-petar-iliev-everything-is-knowable.json)
* [Harry Deutsch and Oliver Marshall, Alonzo Church, Stanford Encyclopedia of Philosophy](../../sources/harry-deutsch-and-oliver-marshall-alonzo-church-stanford-encyclopedia-of-philosophy.json)
* [Julian J. Schlöder, Counterfactual Knowability Revisited](../../sources/julian-j-schloder-counterfactual-knowability-revisited.json)
* [Mark Jago, Closure on Knowability, 2010](../../sources/mark-jago-closure-on-knowability-2010.json)
* [Neil Tennant, Is Every Truth Knowable? A Reply to Williamson](../../sources/neil-tennant-is-every-truth-knowable-a-reply-to-williamson.json)
* [Paolo Maffezioli, Alberto Naibo and Sara Negri, The Church-Fitch Knowability Paradox in the Light of Structural Proof Theory, 2013](../../sources/paolo-maffezioli-alberto-naibo-and-sara-negri-the-church-fitch-knowability-paradox.json)
* [Timothy Williamson, Edgington on Possible Knowledge of Unknown Truth](../../sources/timothy-williamson-edgington-on-possible-knowledge-of-unknown-truth.json)
* [Timothy Williamson, Tennant’s Troubles](../../sources/timothy-williamson-tennants-troubles.json)
* [Wesley H. Holliday, Knowledge, Time, and Paradox](../../sources/wesley-h-holliday-knowledge-time-and-paradox.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
