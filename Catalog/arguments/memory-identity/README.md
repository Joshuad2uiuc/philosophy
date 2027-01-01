# Locke and Reid · Memory and personal identity

Must the general remember his childhood punishment to be the same person as the boy who suffered it?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/MemoryIdentity/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/MemoryIdentity/Readings.lean) · [Comparison](../../../Philosophy/Arguments/MemoryIdentity/Comparison.lean) · [Revision](../../../Philosophy/Arguments/MemoryIdentity.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The reach of consciousness](readings/original.json) | An exact account exists if and only if recall is transitive and both of the following tests hold. If two distinct stages recall the same stage, one must recall the other. If a single stage recalls two distinct stages, one of those two must recall the other. | [`exact_iff`](results/original-exact-iff.json) |
| [Identity despite forgetting](readings/contrast.json) | No admissible rule also requires direct recall for identity across times. Joining stages by chains of recall in either direction is admissible. Every admissible rule identifies the general with the boy despite the missing recall. | [`brave_officer`](results/contrast-brave-officer.json) |

## Alternative assumptions

* [Can separately available cues rescue the direct memory test if no single cue restores every link?](readings/alternatives.json)
* [Does forgetting the punishment sever the general’s connection to childhood if another childhood episode is accessible?](readings/boundary.json)

## Related arguments

When does holding a person answerable for the past revive Reid’s objection to a direct memory test?

* [Direct · Reid’s sequence forces identity with the boy without direct recollection.](readings/exchange-direct.json)
* [Every · Forensic compatibility across all stages requires precisely the frozen conditions for an exact account.](readings/exchange-every.json)
* [Some · In the officer case these requirements are compatible iff the boy stage is not marked.](readings/exchange-some.json)
* [Final · At the last assessment, answering for the boy is feasible exactly when awareness is restored.](readings/exchange-final.json)
* [Deed · In the final assessment, accountability for orchard theft needs access to that act itself.](readings/exchange-deed.json)
* [Court · The public rule agrees with awareness exactly when the files distinguish its two values.](readings/exchange-court.json)
* [Bar · With a culpable cause, the categorical bar and public rule agree on all cases iff files coincide.](readings/exchange-bar.json)
* [Public · Reid’s history supports universal public charging iff the files merge the two states.](readings/exchange-public.json)
* [Presume · Voluntary and involuntary cases diverge under uncertainty and agree when absence is established.](readings/exchange-presume.json)

## Comparing interpretations

Can a tribunal use that inference to identify the boy on the basis of a claimant’s memories or a dossier?

Yes requires a warrant in the present evidence, with disjunction requiring a supported side. Negative claims must survive every refinement. A no withholds that inference. Identity is transitive and two distinct simultaneous stages cannot be one person. All two-claimant tests have simultaneous L and R. Coaching means rehearsing supplied details. Where explicitly stipulated, the audit rule says each report with a documented trace and coaching excluded establishes that claimant’s identity with the boy.

| Case | Claim to test | [Completed histories](readings/comparison-completed-histories.json) | [Present warrant](readings/comparison-present-warrant.json) | [Certified present warrant](readings/comparison-certified-present-warrant.json) | [Certified completed histories](readings/comparison-certified-completed-histories.json) |
| --- | --- | --- | --- | --- | --- |
| The officer remembers undergoing the punishment and L genuinely remembers taking the standard as the officer. L has forgotten the punishment. | L is the boy. | [yes](results/comparison-completed-histories-chain.json) | [yes](results/comparison-present-warrant-chain.json) | [yes](results/comparison-certified-present-warrant-chain.json) | [yes](results/comparison-certified-completed-histories-chain.json) |
| Same facts as chain. | L remembers being punished. | [no](results/comparison-completed-histories-chain.json) | [no](results/comparison-present-warrant-chain.json) | [no](results/comparison-certified-present-warrant-chain.json) | [no](results/comparison-certified-completed-histories-chain.json) |
| L reports the event, has a documented trace and did not rehearse supplied details. The trace could come from seeing another child punished. No audit rule is given. | L is the boy. | [no](results/comparison-completed-histories-witness-example.json) | [no](results/comparison-present-warrant-witness-example.json) | [no](results/comparison-certified-present-warrant-guard-witness.json) | [no](results/comparison-certified-completed-histories-guard-witness.json) |
| L claims first-person recollection of the punishment, has an event-linked trace and no rehearsal. An independent transfer of another subject’s experience remains possible. No audit rule is given. | L is the boy. | [yes](results/comparison-completed-histories-promotion.json) | [yes](results/comparison-present-warrant-promotion.json) | [no](results/comparison-certified-present-warrant-transfer-example.json) | [no](results/comparison-certified-completed-histories-transfer-example.json) |
| Both report and have traces. The audit rule applies. L is cleared of coaching. | L is the boy and R is not. | [yes](results/comparison-completed-histories-chosen.json) | [yes](results/comparison-present-warrant-chosen.json) | [yes](results/comparison-certified-present-warrant-chosen.json) | [yes](results/comparison-certified-completed-histories-chosen.json) |
| Both report and have traces. The audit rule applies. Neither coaching nor absence of coaching is settled for either. | L or R is the boy. | [no](results/comparison-completed-histories-no-information.json) | [no](results/comparison-present-warrant-both-open.json) | [no](results/comparison-certified-present-warrant-both-open.json) | [no](results/comparison-certified-completed-histories-no-information.json) |
| As in uncertain, now add only the negation of equivalence of the two coaching claims, as in logic current-8. | L or R is the boy. | [yes](results/comparison-completed-histories-completed.json) | [no](results/comparison-present-warrant-differing.json) | [no](results/comparison-certified-present-warrant-differing.json) | [yes](results/comparison-certified-completed-histories-completed.json) |
| Same facts as negative. | It is impossible that neither claimant is the boy. | [yes](results/comparison-completed-histories-unresolved.json) | [yes](results/comparison-present-warrant-unresolved.json) | [yes](results/comparison-certified-present-warrant-unresolved.json) | [yes](results/comparison-certified-completed-histories-unresolved.json) |
| Both report and have traces. The audit rule applies. A positive disjunction states that L is clear and R coached or R is clear and L coached. | L or R is the boy. | [yes](results/comparison-completed-histories-positive.json) | [yes](results/comparison-present-warrant-positive.json) | [yes](results/comparison-certified-present-warrant-positive.json) | [yes](results/comparison-certified-completed-histories-positive.json) |

## Revisiting the inference

**Common ground** — A present identification with the officer can support identification with the boy through transitivity.

**Assumption under review** — A verified route without copying rules out a rival psychological continuation.

| Case | Claim to test | [Trace](readings/revision-trace.json) | [Certified local route](readings/revision-certified-local-route.json) | [Unbranched continuation](readings/revision-unbranched-continuation.json) |
| --- | --- | --- | --- | --- |
| One successor has a continuous causal and psychological route from the officer, reports the flag in the first person with a trace and is cleared of copying and coaching. The other half was destroyed. There is no rival continuation. | The reporting successor can be identified as the officer. | [yes](results/revision-trace-inherited.json) | [yes](results/revision-certified-local-route-inherited.json) | [yes](results/revision-unbranched-continuation-revised.json) |
| Exactly the same reporting successor. The other half also succeeds. There are two equally continuous, currently distinct successors, with no copying or coaching. The second gives no report. | The reporting successor can be identified as the officer. | [yes](results/revision-trace-inherited.json) | [yes](results/revision-certified-local-route-inherited.json) | [no](results/revision-unbranched-continuation-revised.json) |

[Proposed reading](readings/reconsideration.json) — Retain transitivity through the officer. Narrow certification by checking the rival continuation independently of reports.

A silent division permits a consistent but unwarranted selection on both old tests. The revision licenses only the sole route on these facts.

**Limit** — Two possible successors are modeled for one source. The absence of identification leaves questions of survival open.

**Proofs** — [`restore`](results/reconsideration-restore.json) · [`original`](results/reconsideration-original.json)

## Sources

* [Derek Parfit, Personal Identity (1971)](../../sources/derek-parfit-personal-identity-1971.json)
* [Harold Noonan, Personal Identity](../../sources/harold-noonan-personal-identity.json)
* [Jessica Gordon-Roth, Locke on Personal Identity, Stanford Encyclopedia of Philosophy](../../sources/jessica-gordon-roth-locke-on-personal-identity-stanford-encyclopedia-of-philosophy.json)
* [John Locke, An Essay Concerning Human Understanding](../../sources/john-locke-an-essay-concerning-human-understanding.json)
* [John Locke and William Molyneux, Correspondence (1694)](../../sources/john-locke-and-william-molyneux-correspondence-1694.json)
* [Klein and Nichols, Memory and the Sense of Personal Identity](../../sources/klein-and-nichols-memory-and-the-sense-of-personal-identity.json)
* [Marko Simendić, Locke’s Person Is a Relation](../../sources/marko-simendic-lockes-person-is-a-relation.json)
* [Peng Zhang, Approximating the Weighted Minimum Label s–t Cut Problem (2020)](../../sources/peng-zhang-approximating-the-weighted-minimum-label-st-cut-problem-2020.json)
* [Ruth Boeker, Locke and Hume on Personal Identity](../../sources/ruth-boeker-locke-and-hume-on-personal-identity.json)
* [Sydney Shoemaker, Careers and Quareers, A Reply to Burge](../../sources/sydney-shoemaker-careers-and-quareers-a-reply-to-burge.json)
* [Thomas Reid, Essays on the Intellectual Powers of Man (1785), adapted by Jonathan Bennett](../../sources/thomas-reid-essays-on-the-intellectual-powers-of-man-1785-adapted-by-jonathan.json)
* [Tyler Burge, De Se Preservation and Personal Identity](../../sources/tyler-burge-de-se-preservation-and-personal-identity.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
