[Logic](../Logic.md) · [Worked examples](../LogicExamples.md) · [Lean module](../../Philosophy/Examples/Parcel.lean) · [Client tests](../../Tests/ParcelExamples.lean) · [Assumptions](../../Catalog/logics/studies/readings/parcel.json)

# Two questions about a parcel

**If we know which inferences a logic accepts, can we recover the values it allows?**

We keep the truth conditions for negation, conjunction and disjunction fixed. An atom may have positive support, negative support, both or neither. Each atom independently draws from the same set of allowed values. True alone and false alone are always available. A conclusion must have positive support whenever all the premises do.

## Can the reports hold together in all four logics?

Yes. Assign north false alone and south true alone. This satisfies both “north or south” and “not north” without using a gap or a contradiction.

[`feasible`](../../Philosophy/Examples/Parcel.lean#L34) · [Record](../../Catalog/logics/studies/results/parcel-feasible.json)

## With no reports, is “north or not north” guaranteed?

Exactly when the rules exclude gaps. If neither side has support, their disjunction has none.

[`gap_test`](../../Philosophy/Examples/Parcel.lean#L45) · [`classical_answers`](../../Philosophy/Examples/Parcel.lean#L101) · [`k3_answers`](../../Philosophy/Examples/Parcel.lean#L109) · [Record](../../Catalog/logics/studies/results/parcel-gap-test.json)

## Given “north or south” and “not north”, must we accept “south”?

Exactly when the rules exclude gluts. If north can have both signs, it can support the disjunction and also its own denial while south is false alone.

[`glut_test`](../../Philosophy/Examples/Parcel.lean#L64) · [`lp_answers`](../../Philosophy/Examples/Parcel.lean#L106) · [`fde_answers`](../../Philosophy/Examples/Parcel.lean#L115) · [Record](../../Catalog/logics/studies/results/parcel-glut-test.json)

## Could two different restrictions give the same pair of answers?

No. The first answer settles whether gaps are allowed and the second settles whether gluts are allowed. The other two values are available by assumption.

[`identify`](../../Philosophy/Examples/Parcel.lean#L84) · [Record](../../Catalog/logics/studies/results/parcel-identify.json)

## Scope

This identifies the allowed atomic values in one four-value family. Other connectives, restrictions on joint assignments or rules for accepting a conclusion can change the result. An empty set of allowed values would pass both tests vacuously.

## Sources and credit

- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#TrueFalsNeitBoth), §§2.2–2.3, gaps, gluts and the four truth values. Marcos, Přenosil and Egré compare the three- and four-valued matrices. We use only formulas without constants.
- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#ManyValuLogi), §3.6, Many-Valued Logics. Priest, Tanaka and Weber explain how the designated values affect consequence. The two questions and identification proof are our comparison.

## Compare

[Which depot has the parcel?](parcel-lp.md) · [Strong Kleene logic and its neighbors](logic-manyvalued.md) · [A disputed catalogue entry](catalogue-fde.md) · [What a second scan can undo](repairs.md) · [LP with an explicit consistency operator](formal-consistency.md) · [Priest’s minimally inconsistent LP](minimal-lp.md) · [Bochvar’s weak Kleene logic (B₃)](bochvar.md)
