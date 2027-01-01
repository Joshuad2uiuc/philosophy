[Logic](../Logic.md) · [Worked examples](../LogicExamples.md) · [Lean module](../../Philosophy/Examples/Paradox.lean) · [Client tests](../../Tests/ParadoxExamples.lean) · [Assumptions](../../Catalog/logics/studies/readings/parcel-lp.json)

# Which depot has the parcel?

**Tracking says the parcel is at the north or south depot. A scan says it is absent from north. Can we infer south?**

Read each report as a claim with positive support. In LP the same claim can also have negative support. An inference succeeds if the conclusion has positive support whenever all the premises do.

## Can both reports have positive support while south lacks it?

Yes. Suppose records both place the parcel at north and deny it is there. The first record supports the tracking report and the second supports the scan. South can be false only.

[`Parcel.counterexample`](../../Philosophy/Examples/Paradox.lean#L187) · [Record](../../Catalog/logics/studies/results/parcel-lp-parcel-counterexample.json)

## Would it help to add a report denying that the parcel is both present and absent at north?

No. Even when the northern records conflict, LP gives positive support to that denial. Adding a formula that already holds in every model rules out no possibilities.

[`Parcel.check_fails`](../../Philosophy/Examples/Paradox.lean#L192) · [`Parcel.check_valid`](../../Philosophy/Examples/Paradox.lean#L162) · [`Parcel.check_redundant`](../../Philosophy/Examples/Paradox.lean#L169) · [Record](../../Catalog/logics/studies/results/parcel-lp-parcel-check-fails.json)

## What if we rule out conflicting records at north?

Now south follows. The negative scan excludes positive support at north, so south must support the tracking report. This still allows negative evidence at south, as the second assignment shows.

[`Parcel.of_consistent`](../../Philosophy/Examples/Paradox.lean#L156) · [`Parcel.repaired`](../../Philosophy/Examples/Paradox.lean#L202) · [Record](../../Catalog/logics/studies/results/parcel-lp-parcel-of-consistent.json)

## Scope

The model checks what follows from the reports. Establishing that a particular scan is reliable requires independent evidence.

## Sources and credit

- [The Logic of Paradox](https://grahampriest.net/?ddownload=793), §IV, pp. 226–227, disjunctive syllogism and non-contradiction. Priest explains why disjunctive syllogism can fail in LP even though the usual law of non-contradiction remains valid.
- [Introduction to Logic, Chapter 11, The Logic of Paradox](https://www.ryansimonelli.com/uploads/1/3/3/4/133499356/simonelli_-_introduction_to_logic_chapter_11_02.pdf), §11.4, Validity in LP, pp. 183–184, truth table for disjunctive syllogism. Simonelli identifies the case where “P is both true and false and Q is just false.” We give the two claims a parcel-tracking interpretation.
- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#ManyValuLogi), §3.6, Many-Valued Logics. Graham Priest, Koji Tanaka and Zach Weber give the tables for LP and discuss reading values in terms of commitments.

## Compare

[Kleene’s logic of order (KO)](kleene-order.md) · [Strong Kleene logic and its neighbors](logic-manyvalued.md) · [A disputed catalogue entry](catalogue-fde.md) · [Two questions about a parcel](parcel.md) · [LP with an explicit consistency operator](formal-consistency.md) · [Priest’s minimally inconsistent LP](minimal-lp.md) · [Adaptive logic with two ways to handle conflicts](adaptive.md)
