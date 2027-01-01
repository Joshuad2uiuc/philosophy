[Logic](../Logic.md) · [Worked examples](../LogicExamples.md) · [Lean module](../../Philosophy/Examples/Reasons.lean) · [Client tests](../../Tests/ReasonsExamples.lean) · [Assumptions](../../Catalog/logics/studies/readings/library-nmms.json)

# Is the book on the shelf?

**When does a missing reason for a claim amount to a reason against it?**

We follow one library copy through a catalogue listing, a checkout and a later reshelving scan. At each stage the NMMS calculus tests separately whether the record supports shelf presence and whether it rules shelf presence out.

## The catalogue lists the copy. Does that settle whether it is on the shelf?

Neither verdict follows. The listing gives no positive support for shelf presence, and the record is compatible with the copy being there.

[`Library.silence`](../../Philosophy/Examples/Reasons.lean#L158) · [`verdicts`](../../Philosophy/Examples/Reasons.lean#L36) · [Record](../../Catalog/logics/studies/results/library-nmms-library-silence.json)

## What changes when a checkout appears beside the listing?

The table treats shelf presence as incompatible with that pair of records. We can now conclude that the copy is off the shelf.

[`Library.loan_opposes`](../../Philosophy/Examples/Reasons.lean#L165) · [`Library.circulation_table`](../../Philosophy/Examples/Reasons.lean#L144) · [Record](../../Catalog/logics/studies/results/library-nmms-library-loan-opposes.json)

## Must we delete the checkout before a reshelving scan can reverse the verdict?

No. With all three records present, we can conclude that the copy is back on the shelf. The earlier reason for denying shelf presence no longer holds in this fuller context.

[`Library.reversal`](../../Philosophy/Examples/Reasons.lean#L171) · [`Library.shelf_iff`](../../Philosophy/Examples/Reasons.lean#L152) · [Record](../../Catalog/logics/studies/results/library-nmms-library-reversal.json)

## Scope

The example stipulates how to read these three records. It supplies no general rule that the latest scan wins or that every unconfirmed claim is false.

## Sources and credit

- [SEP · Non-monotonic Logic](https://plato.stanford.edu/entries/logic-nonmonotonic/#ClosWorlAssu), §3.1, The closed-world assumption, discussion of negation as failure. Christian Strasser and G. Aldo Antonelli describe systems that allow a negative default when a proof is missing. Our library example requires separate grounds for a negative verdict.
- [Reasons for Logic, Logic for Reasons](https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%202.pdf#page=2), Chapter 2, §2.1, pp. 55–56, and §2.3, p. 67, condition II. Robert B. Brandom distinguishes giving a reason for a claim from giving grounds incompatible with it. Negation makes the latter relation explicit.
- [Reasons for Logic, Logic for Reasons](https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%203.pdf#page=7), Chapter 3, §§3.1.2–3.1.3, pp. 109 and 114–115, rule R¬ and condition II. Ulf Hlobil shows how to test for a negative conclusion by adding the disputed claim to the premises and checking for incompatibility.

## Compare

[A match that got wet](match-nmms.md) · [Two buttons and a stage curtain](curtain-nmms.md)
