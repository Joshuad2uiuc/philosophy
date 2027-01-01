[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Repairs.lean) · [Client tests](../../Tests/StudyRepairs.lean) · [Assumptions](../../Catalog/logics/studies/readings/repairs.json)

# What a second scan can undo

**Do three ways of recovering “south” still agree once the scans conflict?**

The first report says “north or south”. A scan says “not north”. Compare three policies. In LP° add a consistency certificate for each report. In minimally inconsistent LP (LPm) prefer models whose sets of conflicting atoms are minimal under inclusion. In Bochvar’s B₃ require true reports and let a missing value spread to every formula containing it.

## Before any further scans, do all three policies warrant “south”?

Yes. The reports can both be true with north false and south true. The disjunction mentions south, so a true disjunction in B₃ also requires an ordinary value for south. Ordinary LP alone still allows both signs at north.

[`Scans.before`](../../Philosophy/Logic/Studies/Repairs.lean#L93) · [`feasible_iff`](../../Philosophy/Logic/Studies/Repairs.lean#L38) · [`vocabulary`](../../Philosophy/Logic/Studies/Repairs.lean#L58) · [Record](../../Catalog/logics/studies/results/repairs-scans-before.json)

## Now a second scan says “north”. What happens to “south”?

LPm withdraws it. A model with both signs at north and only negative support at south is now minimal. Every model has to retain the conflict at north. The reports and their certificates have no joint model, and B₃ cannot make all three reports true. Both of those policies now license any conclusion vacuously.

[`Scans.after`](../../Philosophy/Logic/Studies/Repairs.lean#L128) · [`Scans.surviving`](../../Philosophy/Logic/Studies/Repairs.lean#L109) · [`Scans.impossible`](../../Philosophy/Logic/Studies/Repairs.lean#L121) · [Record](../../Catalog/logics/studies/results/repairs-scans-after.json)

## When do certification and minimal LP agree for every conclusion?

Exactly when a classical model exists or every minimal model assigns both signs to every atom. The second possibility matters. With a single atom and both its affirmation and denial on file, LPm still has a model but every formula receives both signs.

[`agreement`](../../Philosophy/Logic/Studies/Repairs.lean#L66) · [`certification`](../../Philosophy/Logic/Studies/Repairs.lean#L34) · [Record](../../Catalog/logics/studies/results/repairs-agreement.json)

## Scope

The comparison uses a shared propositional language without constants. Certificates apply to whole premises. The general test for agreement allows the case of no minimal models. Both stages of the scan example have explicit minimal models. The example and the comparison are our own.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#LogiFormInco), §3.5, Logics of Formal Inconsistency. The tradition initiated by Newton da Costa motivates expressing consistency in the language, gentle explosion and classical recovery. The specific semantics here is LP°.
- [Truth in a Logic of Formal Inconsistency: How classical can it get?](https://discovery.ucl.ac.uk/id/eprint/10066276/1/Paper%20with%20additions.pdf), §2.2, Definitions 11–13 and 16, Proposition 17, manuscript pp. 9–10. Picollo gives the meaning of the consistency operator. Requiring a certificate for every report is our policy.
- [Minimally Inconsistent LP](https://doi.org/10.1093/acprof:oso/9780199263301.003.0017), §§16.4–16.5, pp. 224–225, definition of the consistency ordering and Facts 1–3. Priest orders models by strict inclusion of contradictory atomic facts. He contrasts a conflict on an atom used in the inference with a conflict elsewhere and proves classical recovery.
- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#TwoThreTrutValuGapsGlut), §2.2, From two to three truth values: gaps and gluts. João Marcos, Adam Přenosil and Paul Egré present the weak Kleene tables and the truth preservation rule for Bochvar’s B₃.

## Compare

[Two questions about a parcel](parcel.md) · [LP with an explicit consistency operator](formal-consistency.md) · [Priest’s minimally inconsistent LP](minimal-lp.md) · [Bochvar’s weak Kleene logic (B₃)](bochvar.md)
