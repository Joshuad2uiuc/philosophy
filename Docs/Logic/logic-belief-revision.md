[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Revision.lean) · [Client tests](../../Tests/StudyRevision.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-belief-revision.json)

# Belief revision by ranked worlds

**How should we accept new information that conflicts with what we believed?**

Lower ranks mean greater plausibility. We initially accept what holds at every world of least rank. Revision takes all least-ranked worlds satisfying the input. In the lamp example, the lamp is dark exactly when the fuse has blown, the bulb has broken or both. We add the whole-number costs of the faults.

## Both parts were thought sound. If the lamp is dark and each fault costs one, what should we believe?

Darkness rules out the only prior world. Each single fault costs one and the double fault costs two. Revision keeps both single-fault explanations, so neither fault individually follows.

[`Lamp.tied_faults`](../../Philosophy/Logic/Studies/Revision.lean#L112) · [Record](../../Catalog/logics/studies/results/logic-belief-revision-lamp-tied-faults.json)

## At equal costs, what if the report says both that the lamp is dark and that the fuse works?

Only the broken-bulb explanation survives. Because one best explanation of darkness already has a working fuse, we can simply filter those best explanations by the extra information.

[`Lamp.working_fuse`](../../Philosophy/Logic/Studies/Revision.lean#L124) · [Record](../../Catalog/logics/studies/results/logic-belief-revision-lamp-working-fuse.json)

## Keeping the same initial belief that both parts work, when would darkness alone justify inferring a blown fuse?

For any positive costs, darkness warrants that conclusion exactly when the fuse fault costs less than the bulb fault. Reversing their order changes the inference while keeping the prior world fixed.

[`Lamp.fuse_iff_cheaper`](../../Philosophy/Logic/Studies/Revision.lean#L134) · [Record](../../Catalog/logics/studies/results/logic-belief-revision-lamp-fuse-iff-cheaper.json)

## Scope

The ranking is fixed for one revision. These results cover selected AGM postulates and their consequences. They leave open how to choose the ranking, how to change it for later inputs and whether every suitable revision policy can be represented this way.

## Sources and credit

- [SEP · Logic of Belief Revision](https://plato.stanford.edu/entries/logic-belief-revision/#Revi), §3 Revision, basic and supplementary postulates. Sven Ove Hansson presents the AGM approach of Alchourrón, Gärdenfors and Makinson. The selected world sets test success, consistency, compatibility and the effect of adding a conjunct.
- [SEP · Logic of Belief Revision](https://plato.stanford.edu/entries/logic-belief-revision/#PossWorlMode), §4 Possible world modelling, diagrams 1–2. Hansson explains Adam Grove’s selection of the nearest sphere meeting the input. We represent nested spheres by natural-number ranks.
- [A Unified View of Propositional Knowledge Base Updates](https://ijcai.org/proceedings/1989/0226.pdf), §3.2, Theorem 3.1, p. 1415. Selection of minimal models in a total preorder. We use the construction for one ranking and supply our own examples.

## Compare

[Preferential and ranked nonmonotonic logic](logic-nonmonotonic.md) · [Circumscription in logic-based AI](logic-ai.md)
