[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Programs.lean) · [Client tests](../../Tests/StudyPrograms.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-dynamic.json)

# Propositional dynamic logic and repetition

**How much do the possible final states of a program tell us about its execution?**

A program relates initial states to successful final states. A box checks all such states and a diamond asks for one. Programs may sequence actions, choose alternatives, test a condition or repeat a finite number of times, including zero.

## Can choosing between stamping and posting at every round send a blank letter when choosing just once cannot?

Yes. Stamping alone leaves it in the office and posting alone requires a stamp. Choosing anew allows one stamp followed by one posting.

[`Letter.mixed_rounds`](../../Philosophy/Logic/Studies/Programs.lean#L171) · [Record](../../Catalog/logics/studies/results/logic-dynamic-letter-mixed-rounds.json)

## If a service round can idle instead of sending the next item, does the set of possible final counts change?

No. Both policies can finish. Every exit empties the queue and leaves the sent count equal to the original sum of waiting and sent items.

[`Queue.drain_iff`](../../Philosophy/Logic/Studies/Programs.lean#L209) · [Record](../../Catalog/logics/studies/results/logic-dynamic-queue-drain-iff.json)

## Can either policy keep running forever?

Exactly when the queue starts nonempty and idling is allowed. Repeated idling keeps the guard true, while mandatory sending consumes one item per round.

[`Queue.stalls_iff`](../../Philosophy/Logic/Studies/Programs.lean#L248) · [Record](../../Catalog/logics/studies/results/logic-dynamic-queue-stalls-iff.json)

## Scope

Infinite repetition is tested separately with Streett’s additional operator. An enabled action can be postponed forever because no fairness condition is imposed.

## Sources and credit

- [SEP · Propositional Dynamic Logic](https://plato.stanford.edu/entries/logic-dynamic/#SyntSema), §2.1, Syntax and semantics, transition relations and valuation clauses. Nicolas Troquard and Philippe Balbiani give the relational semantics for the propositional program logic introduced by Fischer and Ladner.
- [SEP · Propositional Dynamic Logic](https://plato.stanford.edu/entries/logic-dynamic/#HoarCalcPDL), §3.2, Hoare calculus and PDL, definition of the while loop. A loop combines a test before each repetition with a test for exit. The queue proof applies the invariant rule to this encoding.
- [SEP · Propositional Dynamic Logic](https://plato.stanford.edu/entries/logic-dynamic/#TotaCorr), §3.3, Total correctness, semantics of infinite repetition. The authors distinguish partial correctness from termination and describe Streett’s extension for infinite repetition.
- [An Elementary Proof of the Completeness of PDL](https://doi.org/10.1016/0304-3975%2881%2990019-0), p. 114, Semantics and The Segerberg axioms, especially (6)–(7). The clauses for composition, choice and finite paths support the induction argument. The guard tests follow the SEP treatment.

## Compare

[The logic of action and the frame problem](logic-action.md) · [Logic of agency (STIT)](stit.md) · [Temporal logic on runs and branching trees](logic-temporal.md)
