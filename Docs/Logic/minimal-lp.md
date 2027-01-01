[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/MinimalLP.lean) · [Client tests](../../Tests/StudyMinimalLP.lean) · [Assumptions](../../Catalog/logics/studies/readings/minimal-lp.json)

# Priest’s minimally inconsistent LP

**When can we rule out one side of a disjunction even though the evidence can be inconsistent?**

LP permits an atom to be true, false or both. In LPm a model of the premises survives if no other model of those premises has a proper subset of its atoms marked both. A conclusion must have positive support in every surviving model.

## Either the sensor or the switch failed. The sensor did not fail. Must the switch have failed?

LPm says yes. A consistent model satisfies both premises, so every surviving model is classical. Ordinary LP also admits a counterexample where the sensor both failed and did not fail while the switch worked.

[`Reports.switch_inference`](../../Philosophy/Logic/Studies/MinimalLP.lean#L132) · [Record](../../Catalog/logics/studies/results/minimal-lp-reports-switch-inference.json)

## Does a conflicting report about the battery defeat the switch inference as a conflicting sensor report would?

No. The battery conflict can stand alone. A further conflict about the sensor would be avoidable. Forcing a conflict about the sensor itself instead makes the original LP counterexample minimal.

[`Reports.location_matters`](../../Philosophy/Logic/Studies/MinimalLP.lean#L216) · [Record](../../Catalog/logics/studies/results/minimal-lp-reports-location-matters.json)

## Suppose either the sensor reports conflict or the switch and battery reports both conflict. Must the sensor reports conflict?

No. A model with conflicts just on the switch and battery survives alongside one with a conflict just on the sensor. Neither set of inconsistent atoms contains the other.

[`Reports.incomparable`](../../Philosophy/Logic/Studies/MinimalLP.lean#L244) · [Record](../../Catalog/logics/studies/results/minimal-lp-reports-incomparable.json)

## General result

With a classical model of the premises, minimal LP consequence agrees with bivalent consequence.

[`classical_recovery`](../../Philosophy/Logic/Studies/MinimalLP.lean#L66) · [Record](../../Catalog/logics/studies/results/minimal-lp-classical-recovery.json)

## Scope

The comparison uses propositional models. It covers withdrawal after adding a premise and leaves proof procedures, quantifiers and the interpretation of true contradictions open.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#ManyValuLogi), §3.6, Many-Valued Logics. Graham Priest, Koji Tanaka and Zach Weber explain LP, its designated values and the counterexample to explosion.
- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#AdapLogi), §3.4, Adaptive Logics. The authors distinguish loss of consequences when premises change from changes within a proof. Only the first kind of change is studied here.
- [Minimally Inconsistent LP](https://doi.org/10.1093/acprof:oso/9780199263301.003.0017), §§16.4–16.5, pp. 224–225, definition of the consistency ordering and Facts 1–3. Priest orders models by strict inclusion of contradictory atomic facts. He contrasts a conflict on an atom used in the inference with a conflict elsewhere and proves classical recovery.
- [On Priest on nonmonotonic and inductive logic](https://consequently.org/papers/on-priest-on-nonmonotonic.pdf), pp. 1–2, disjunctive syllogism. Restall presents the inference from p or q and the denial of p to q. The equipment examples are our applications.

## Compare

[Which depot has the parcel?](parcel-lp.md) · [LP with an explicit consistency operator](formal-consistency.md) · [Adaptive logic with two ways to handle conflicts](adaptive.md) · [What a second scan can undo](repairs.md) · [Two questions about a parcel](parcel.md) · [Bochvar’s weak Kleene logic (B₃)](bochvar.md)
