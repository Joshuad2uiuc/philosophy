# Kripke · Names and descriptions

Can the description of Alexander’s teacher track Aristotle even in situations where someone else teaches Alexander?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Naming/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Naming/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Naming/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Naming.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A role that can change hands](readings/original.json) | The name of a and the term t are interchangeable without affecting truth in every context at w if and only if they denote exactly the same objects at w and at every world reachable from w in finitely many steps. | [`modal_criterion`](results/original-modal-criterion.json) |
| [The actual holder of the role](readings/contrast.json) | At every world the name and this description give the same truth value in every test. | [`rigidified`](results/contrast-rigidified.json) |

## Alternative assumptions

* [Does distinguishing each person locally let modal tests detect a change of teacher?](readings/alternatives.json)
* [Can two rigid expressions still pick out different people after a name has been passed on?](readings/boundary.json)

## Related arguments

Can a descriptive cluster survive Aristotle’s possible loss of every achievement?

* [Ordinary · Does a description based on a specified rule track Aristotle?](readings/exchange-ordinary.json)
* [Inclusive · Can one lose each deed yet necessarily possess some clue?](readings/exchange-inclusive.json)
* [Best · Could any one admissible rule secure substitution?](readings/exchange-best.json)
* [Fix · Can a cluster be rigidified at one or more contexts?](readings/exchange-fix.json)

## Comparing interpretations

Can a description replace Aristotle for the inference at issue?

Yes licenses substitution across all alternatives in the specified use. Distinguish one utterance across worlds from a rule across contexts and an attribution of belief. Require the relevant presentation to be available in the belief case.

| Case | Claim to test | [Repeat the initial index](readings/comparison-repeat-the-initial-index.json) | [Index at each use](readings/comparison-index-at-each-use.json) | [Check the attribution](readings/comparison-check-the-attribution.json) |
| --- | --- | --- | --- | --- |
| A alone teaches in the utterance world. Elsewhere A dies in infancy and B teaches. Both are evaluated. | Replace the name for A throughout by the unmodified teacher description. | [no](results/comparison-repeat-the-initial-index-local-use.json) | [no](results/comparison-index-at-each-use-local-use.json) | [no](results/comparison-check-the-attribution-local-use.json) |
| Same worlds. Fix the teacher at the utterance world, where A alone teaches. | Replace the name by the actual teacher throughout this evaluation. | [yes](results/comparison-repeat-the-initial-index-local-use.json) | [yes](results/comparison-index-at-each-use-local-use.json) | [yes](results/comparison-check-the-attribution-local-use.json) |
| A alone teaches at every evaluated world. | Replace the name by the ordinary teacher description on these alternatives. | [yes](results/comparison-repeat-the-initial-index-local-use.json) | [yes](results/comparison-index-at-each-use-local-use.json) | [yes](results/comparison-check-the-attribution-local-use.json) |
| B alone teaches at the utterance world. A remains the inherited bearer. | Replace the name by the actual teacher throughout this evaluation. | [no](results/comparison-repeat-the-initial-index-local-use.json) | [no](results/comparison-index-at-each-use-local-use.json) | [no](results/comparison-check-the-attribution-local-use.json) |
| Two contexts preserve inherited bearer A. The unique teacher is A at the first and B at the second. | Use actual teacher as a uniform naming rule across both utterances. | [yes](results/comparison-repeat-the-initial-index-preserve.json) | [no](results/comparison-index-at-each-use-refresh.json) | [no](results/comparison-check-the-attribution-refresh.json) |
| Each context introduces a name afresh for its teacher, A then B. Each retains that bearer in modal evaluation. | Use actual teacher for these local stipulations across contexts. | [no](results/comparison-repeat-the-initial-index-preserve.json) | [yes](results/comparison-index-at-each-use-refresh.json) | [yes](results/comparison-check-the-attribution-refresh.json) |
| A is the actual teacher. Modal profiles coincide. In another world a believer judges A a philosopher but lacks access to the original actual state. | Carry the attribution to the proposition involving the original actual teacher. | [yes](results/comparison-repeat-the-initial-index-hearing.json) | [yes](results/comparison-index-at-each-use-hearing.json) | [no](results/comparison-check-the-attribution-belief.json) |
| Same modal match. The believer knows the original actual state, identifies its teacher with A and endorses the philosophical attribution in both presentations. | License that substitution for this believer. | [yes](results/comparison-repeat-the-initial-index-hearing.json) | [yes](results/comparison-index-at-each-use-hearing.json) | [yes](results/comparison-check-the-attribution-belief.json) |

## Revisiting the inference

**Common ground** — Anchor an actual description at its context. Require substitution through all modal tests, including whether a term has a bearer.

**Assumption under review** — Drop universal existence in the two fresh namings. At each site only its own teacher exists.

| Case | Claim to test | [Carry the index](readings/revision-carry-the-index.json) | [Renew the index](readings/revision-renew-the-index.json) | [Compare denotations](readings/revision-compare-denotations.json) |
| --- | --- | --- | --- | --- |
| Two contexts introduce a name for their respective unique teachers, A and B. Each teacher exists only at that site. Both expressions designate that teacher where present and go empty elsewhere. | Allow substitution of the actual teacher in both utterances, evaluating each at both worlds. | [no](results/revision-carry-the-index-carry.json) | [yes](results/revision-renew-the-index-fresh.json) | [yes](results/revision-compare-denotations-with-presence.json) |
| Use those same namings. The name still goes empty where the bearer is absent. The description continues to denote the teacher of its own context there. | Allow substitution in both utterances across both worlds. | [no](results/revision-carry-the-index-carry.json) | [yes](results/revision-renew-the-index-fresh.json) | [no](results/revision-compare-denotations-with-presence.json) |

[Proposed reading](readings/reconsideration.json) — At fresh naming sites compare the entire denotation profile including absences.

A obstinately rigid description fails where the matching name falls silent. The original renew case survives.

**Limit** — The result presupposes that unguarded tests of denotation count.

**Proofs** — [`fresh`](results/reconsideration-fresh.json) · [`returned`](results/reconsideration-returned.json)

## Sources

* [Jason Stanley, Names and Rigid Designation (1997)](../../sources/jason-stanley-names-and-rigid-designation-1997.json)
* [John Searle, Proper Names (1958)](../../sources/john-searle-proper-names-1958.json)
* [Saul Kripke, Naming and Necessity, Lecture II](../../sources/saul-kripke-naming-and-necessity-lecture-ii.json)
* [Scott Soames, Philosophical Analysis in the Twentieth Century, vol. II](../../sources/scott-soames-philosophical-analysis-in-the-twentieth-century-vol-ii.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
