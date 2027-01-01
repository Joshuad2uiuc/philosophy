# Ryle · The intellectualist regress

If a known rule guides an intelligent action, must the agent first think intelligently about that rule?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/IntellectualistRegress/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/IntellectualistRegress/Readings.lean) · [Comparison](../../../Philosophy/Arguments/IntellectualistRegress/Comparison.lean) · [Revision](../../../Philosophy/Arguments/IntellectualistRegress.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The regress of choosing a rule](readings/original.json) | It is false that every intelligent act has an intelligent guide. | [`Practice.regress`](results/original-practice-regress.json) |
| [Using knowledge automatically](readings/contrast.json) | In the practical case every intelligent act applies an appropriate known rule. The opening is intelligent. The requirement that any guiding reflection be intelligent holds, but the demands for explicit prior reflection and for a prior intelligent guide both fail. The other user agrees on every rule known and on the push response, yet fails the test of intelligent opening. | [`automatic_model`](results/contrast-automatic-model.json) |

## Alternative assumptions

* [Can two agents who respond correctly to both signs still differ in use of an instruction?](readings/alternatives.json)
* [Does Ryle’s regress return if planning is required only when rules compete?](readings/boundary.json)

## Related arguments

Can the operation linking knowledge with action be divided into further operations, and would that force the regress of prior plans?

* [Earlier · An intelligent act with a well-founded earlier history rules out a universal demand for prior intelligent guidance.](readings/exchange-earlier.json)
* [Same time · Does the universal demand still fail if guidance may occur at the same time?](readings/exchange-same-time.json)
* [Two acts · Does merely requiring a distinct intelligent guide reinstate the regress?](readings/exchange-two-acts.json)
* [Nested · Can every mixed process have a further mixed component?](readings/exchange-nested.json)
* [Ports · Can an effective whole respond to a rule and affect movement without a proper part directly doing both?](readings/exchange-ports.json)
* [Automatic · Does effective use of known rules plus explicit prior consideration entail earlier intelligent guidance?](readings/exchange-automatic.json)
* [Translated · Does the universal subdivision demand entail the universal earlier-planning demand?](readings/exchange-translated.json)
* [Encoded · Is there a proper part joining both capacities and can subdivision continue?](readings/exchange-encoded.json)
* [Variable · When does a prior command give the dive an intelligent guide?](readings/exchange-variable.json)

## Comparing interpretations

When does supplying or accepting a rule warrant its intelligent use, and when must an earlier performance be postulated?

Yes requires the stated consequence, distinguishing competence, its exercise and a separate earlier intelligent performance. Accepting further statements alone supplies no exercise. On the primary reading genuine grasp of a rule implies ability on some suitable occasion. This licenses no claim of perfect execution. Treat application as drawing or acting on the rule, beyond merely repeating its formulation.

| Case | Claim to test | [Prior](readings/comparison-prior.json) | [Direct](readings/comparison-direct.json) | [Grasp with capacity](readings/comparison-grasp-with-capacity.json) |
| --- | --- | --- | --- | --- |
| The rescuer recites the apt maxim along with irrelevant recipes. No action has occurred. | The recitation alone establishes intelligent application in the rescue. | [no](results/comparison-prior-stop.json) | [no](results/comparison-direct-stop.json) | [no](results/comparison-grasp-with-capacity-stop.json) |
| The pupil accepts A, B and any fixed finite number of added conditionals linking the accepted premises to Z. | The pupil actually infers Z. | [no](results/comparison-prior-stop.json) | [no](results/comparison-direct-stop.json) | [no](results/comparison-grasp-with-capacity-stop.json) |
| Grant acceptance of every conditional in the continuing notebook sequence as a standing state. | A corresponding infinite chain of distinct earlier intelligent performances is required. | [no](results/comparison-prior-stop.json) | [no](results/comparison-direct-stop.json) | [no](results/comparison-grasp-with-capacity-stop.json) |
| The pupil takes the accepted premises to Z by actually applying the apt rule. | At least one application occurs. | [yes](results/comparison-prior-apply-it.json) | [yes](results/comparison-direct-apply-it.json) | [yes](results/comparison-grasp-with-capacity-apply-it.json) |
| The pupil genuinely grasps the inference rule, beyond memorizing its formula. | On some suitable occasion the pupil can apply the rule. | [no](results/comparison-prior-unable.json) | [no](results/comparison-direct-unable.json) | [yes](results/comparison-grasp-with-capacity-capacity.json) |
| Same genuine grasp. A particular difficult occasion arises. | The pupil must successfully apply it on this occasion. | [no](results/comparison-prior-stop.json) | [no](results/comparison-direct-stop.json) | [no](results/comparison-grasp-with-capacity-stop.json) |
| An intelligent rescue has a well-founded past of earlier operations. | Some intelligent performance lacks a distinct earlier intelligent guide. | [invalid](results/comparison-prior-regress.json) | [yes](results/comparison-direct-regress.json) | [yes](results/comparison-grasp-with-capacity-regress.json) |
| An intelligent selection guides a rescue, and the selector itself has no earlier intelligent guide. | A requirement for each intelligent act to have such a guide fails. | [invalid](results/comparison-prior-regress.json) | [yes](results/comparison-direct-regress.json) | [yes](results/comparison-grasp-with-capacity-regress.json) |

## Revisiting the inference

**Common ground** — Intelligent use need not await another intelligent performance. Distinguish grasp of a technique from executing it now.

**Assumption under review** — Any suitable occasion for exercising a grasped method belongs to the practical circumstances currently under assessment.

| Case | Claim to test | [Direct use](readings/revision-direct-use.json) | [Tour opportunities only](readings/revision-tour-opportunities-only.json) | [Question-specific opportunities](readings/revision-question-specific-opportunities.json) |
| --- | --- | --- | --- | --- |
| For the tour the pianist has mastered the selected preludes using a method suited to his present physical constraints. He has yet to start the tour. | The practical attribution entails ability on some suitable occasion under these constraints. | [no](results/revision-direct-use-direct-test.json) | [yes](results/revision-tour-opportunities-only-all-tour.json) | [yes](results/revision-question-specific-opportunities-locked.json) |
| The pianist retains practical knowledge of his former fingering of the concerto. His injury precludes that fingering on tour. He knows another technique exists but has never learned it. | The retained knowledge entails ability to play the concerto on some suitable occasion under the present constraints. | [no](results/revision-direct-use-direct-test.json) | [invalid](results/revision-tour-opportunities-only-all-tour.json) | [no](results/revision-question-specific-opportunities-retained.json) |

[Proposed reading](readings/reconsideration.json) — Distinguish the conditions under which a technique is retained from the conditions under which an agent can presently use it.

The adapted attribution commits us to a possible performance on tour. Retaining the former fingering does not.

**Limit** — The occasions represent suitable circumstances. The model does not derive which circumstances legitimately count as possible.

**Proofs** — [`all_tour`](results/reconsideration-all-tour.json) · [`unbounded`](results/reconsideration-unbounded.json)

## Sources

* [Carlotta Pavese, Knowledge How, Stanford Encyclopedia of Philosophy](../../sources/carlotta-pavese-knowledge-how-stanford-encyclopedia-of-philosophy.json)
* [David Boylan, Knowing How Is Knowing How You Are (or Could Have Been) Able](../../sources/david-boylan-knowing-how-is-knowing-how-you-are-or-could-have-been-able.json)
* [David Löwenstein, Know-how as Competence](../../sources/david-lowenstein-know-how-as-competence.json)
* [Gilbert Ryle, Knowing How and Knowing That](../../sources/gilbert-ryle-knowing-how-and-knowing-that.json)
* [Gilbert Ryle, The Concept of Mind (1949)](../../sources/gilbert-ryle-the-concept-of-mind-1949.json)
* [H. H. P. Clarke, Ryle on Knowing How, An Interpretation and Defence (2012)](../../sources/h-h-p-clarke-ryle-on-knowing-how-an-interpretation-and-defence-2012.json)
* [Henry Clarke, Wiggins on Practical Knowledge](../../sources/henry-clarke-wiggins-on-practical-knowledge.json)
* [Jason Stanley, Know How (2011)](../../sources/jason-stanley-know-how-2011.json)
* [Lewis Carroll, What the Tortoise Said to Achilles (1895)](../../sources/lewis-carroll-what-the-tortoise-said-to-achilles-1895.json)
* [Natalia Waights Hickman, Two Avatars of the Tortoise](../../sources/natalia-waights-hickman-two-avatars-of-the-tortoise.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
