# Plato · The Euthyphro dilemma

Can the gods’ reason for loving an act and the grounds for calling it beloved belong to one kind of explanation?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Euthyphro/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Euthyphro/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Euthyphro/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Euthyphro.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The direction of explanation](readings/original.json) | A unified explanation must explain love by piety whenever piety holds and approval by love whenever love holds. Such a relation exists if and only if piety, love and approval are pairwise distinct aspects. | [`Scene.explanation_criterion`](results/original-scene-explanation-criterion.json) |
| [Motives and grounds for a description](readings/contrast.json) | Unanimous love, beloved status and piety apply to just the first act. One relation explains love by piety and another explains beloved status by love. Each satisfies the constraints on explanation. No single relation can do both jobs. | [`split_senses`](results/contrast-split-senses.json) |

## Alternative assumptions

* [Can a god’s motive depend on other approvals without making unanimous love explain itself?](readings/alternatives.json)
* [Does refusing to cite the gods’ love as its own reason distinguish the property or only the proposed definition?](readings/boundary.json)

## Related arguments

When does service repeat a rejected definition of piety?

* [Gifts · Pious acts are exactly the beloved acts.](readings/exchange-gifts.json)
* [Direct · P ≠ B.](readings/exchange-direct.json)
* [Mediated · Does P ≠ B still follow?](readings/exchange-mediated.json)
* [Ordered · P ≠ B under mediation.](readings/exchange-ordered.json)
* [Compose · Recover the original explanation and P ≠ B.](readings/exchange-compose.json)

## Comparing interpretations

Do the stated agreements supply the unanimous love needed to classify the son's prosecution as pious?

Say yes only for a consequence of the stated divine judgments. The son shares the father's household. Each god loves a prosecution it judges just, including one it considers warranted under an applicable rule. Mere suspension gives no positive support. Treat 9e as a sufficient test for classification while leaving the definition of piety open.

| Case | Claim to test | [From punishment](readings/comparison-from-punishment.json) | [One common warrant](readings/comparison-one-common-warrant.json) | [Individual warrants](readings/comparison-individual-warrants.json) | [Household authority](readings/comparison-household-authority.json) |
| --- | --- | --- | --- | --- | --- |
| All gods love the son's prosecution of his father. | The prosecution counts as pious. | [yes](results/comparison-from-punishment-punishment.json) | [yes](results/comparison-one-common-warrant-one-reason.json) | [yes](results/comparison-individual-warrants-individual.json) | [yes](results/comparison-household-authority-expert.json) |
| All gods regard this prosecution as just. | The prosecution counts as pious. | [yes](results/comparison-from-punishment-punishment.json) | [yes](results/comparison-one-common-warrant-one-reason.json) | [yes](results/comparison-individual-warrants-individual.json) | [yes](results/comparison-household-authority-expert.json) |
| All gods require punishment for unjust killing. Nothing further is known. | The prosecution counts as pious. | [no](results/comparison-from-punishment-punishment.json) | [no](results/comparison-one-common-warrant-one-reason.json) | [no](results/comparison-individual-warrants-individual.json) | [no](results/comparison-household-authority-expert.json) |
| All gods require punishment for unjust killing and judge this death an unjust killing by the father. | The prosecution counts as pious. | [yes](results/comparison-from-punishment-punishment.json) | [no](results/comparison-one-common-warrant-one-reason.json) | [no](results/comparison-individual-warrants-individual.json) | [yes](results/comparison-household-authority-expert.json) |
| All gods hate the father's conduct. Their reasons are unspecified. | The prosecution counts as pious. | [no](results/comparison-from-punishment-punishment.json) | [no](results/comparison-one-common-warrant-one-reason.json) | [no](results/comparison-individual-warrants-individual.json) | [no](results/comparison-household-authority-expert.json) |
| As in death, with all gods judging that this unjust killing warrants prosecution by this son who shares the household. | The prosecution counts as pious. | [yes](results/comparison-from-punishment-punishment.json) | [yes](results/comparison-one-common-warrant-one-reason.json) | [yes](results/comparison-individual-warrants-individual.json) | [yes](results/comparison-household-authority-expert.json) |
| All gods require punishment for unjust killing. One judges this an unjust killing, one suspends judgment. Only the first explicitly regards this prosecution as just. | The prosecution counts as pious. | [no](results/comparison-from-punishment-punishment.json) | [no](results/comparison-one-common-warrant-one-reason.json) | [no](results/comparison-individual-warrants-individual.json) | [no](results/comparison-household-authority-expert.json) |
| Two gods judge the death an unjust killing. One approves the son's prosecution. The other endorses prosecution by any member of the shared household in such a case. These are all the gods. | The prosecution counts as pious. | [yes](results/comparison-from-punishment-punishment.json) | [no](results/comparison-one-common-warrant-one-reason.json) | [yes](results/comparison-individual-warrants-individual.json) | [yes](results/comparison-household-authority-expert.json) |

## Revisiting the inference

**Common ground** — Each god loves the act it judges just. Evidence of unanimous approval must support each god individually.

**Assumption under review** — Classifying an act under the revised proposal at 9e still settles classification under the provisional division of justice at 12e.

| Case | Claim to test | [Separate warrants](readings/revision-separate-warrants.json) | [One common warrant](readings/revision-one-common-warrant.json) | [Assistance with a divine task](readings/revision-assistance-with-a-divine-task.json) |
| --- | --- | --- | --- | --- |
| A fair settlement is actually just. Every god judges it just. The clerk carries it out under an explicit divine commission to assist the gods with the appointed work. No improvement of the gods results. | Count this act as pious on the proposed service account. | [yes](results/revision-separate-warrants-inherited.json) | [yes](results/revision-one-common-warrant-inherited.json) | [yes](results/revision-assistance-with-a-divine-task-cases-of-work.json) |
| The very same just settlement is judged just by all the gods. The clerk acts solely for the contracting citizens in their ordinary affairs. No task, commission or service for the gods is established. | Count this act as pious on the proposed service account. | [yes](results/revision-separate-warrants-inherited.json) | [yes](results/revision-one-common-warrant-inherited.json) | [no](results/revision-assistance-with-a-divine-task-cases-of-work.json) |

[Proposed reading](readings/reconsideration.json) — Keep each god’s warranted approval as a test for unanimous love. The further service account requires a just act assisting in the gods’ work.

A shared judgment of justice survives both cases. Only one stipulated assignment establishes service. An actual just act outside service threatens coextension more strongly than a failure of evidence does.

**Limit** — A commission evidences whose task this is. The reconstruction leaves open how that task is identified and whether assistance requires a further intention.

**Proofs** — [`inherited`](results/reconsideration-inherited.json) · [`return_panel`](results/reconsideration-return-panel.json)

## Sources

* [Paul Woodruff, Plato’s Shorter Ethical Works, Stanford Encyclopedia of Philosophy](../../sources/paul-woodruff-platos-shorter-ethical-works-stanford-encyclopedia-of-philosophy.json)
* [Plato, Apology, trans. Benjamin Jowett](../../sources/plato-apology-trans-benjamin-jowett.json)
* [Plato, Euthyphro, trans. Benjamin Jowett](../../sources/plato-euthyphro-trans-benjamin-jowett.json)
* [Plato, Euthyphro, trans. David Horan](../../sources/plato-euthyphro-trans-david-horan.json)
* [Plato, Euthyphro, trans. Harold North Fowler](../../sources/plato-euthyphro-trans-harold-north-fowler.json)
* [R. E. Allen, Plato’s Euthyphro and the Earlier Theory of Forms](../../sources/r-e-allen-platos-euthyphro-and-the-earlier-theory-of-forms.json)
* [S. Marc Cohen, Socrates on the Definition of Piety, 1971](../../sources/s-marc-cohen-socrates-on-the-definition-of-piety-1971.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
