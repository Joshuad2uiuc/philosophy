[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Resources.lean) · [Client tests](../../Tests/StudyResources.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-linear.json)

# Linear logic

**Can the same ticket cover two requests?**

A single-conclusion proof starts with a count of linear atoms and a separate supply of reusable atoms. Tensor splits the stock, additive conjunction prepares for either request and additive disjunction lets the prover choose.

## Can one ticket cover either request for a ticket? Can it cover both at once?

One ticket suffices to offer either alternative. It covers both simultaneous requests exactly when that kind of ticket can be reused.

[`Linear.one_ticket`](../../Philosophy/Logic/Studies/Resources.lean#L127) · [Record](../../Catalog/logics/studies/results/logic-linear-linear-one-ticket.json)

## How do we check a nested tensor order with several kinds of ticket?

Count the leaves of each kind. The linear stock can never exceed demand. Every shortfall must have a reusable source. These conditions also suffice to build a proof.

[`Linear.bill_iff`](../../Philosophy/Logic/Studies/Resources.lean#L62) · [Record](../../Catalog/logics/studies/results/logic-linear-linear-bill-iff.json)

## Can we reserve a fixed share before learning which request arrives?

With one ticket each of two kinds, choosing what to spend after hearing the request works. Reserving a fixed share first leaves no single stock that pays either exact request. The converse of distribution fails.

[`Linear.split_too_early`](../../Philosophy/Logic/Studies/Resources.lean#L152) · [Record](../../Catalog/logics/studies/results/logic-linear-linear-split-too-early.json)

## Scope

The fragment has atomic assumptions and three connectives on the right. Reuse is available only for the marked atoms. The counting criterion covers tensor goals built out of atoms.

## Sources and credit

- [SEP · Linear Logic](https://plato.stanford.edu/entries/logic-linear/#SeqCal), §2.1, Sequent calculus. Roberto Di Cosmo and Dale Miller explain the rules of Girard’s linear logic and the special status of exponential assumptions.
- [SEP · Linear Logic](https://plato.stanford.edu/entries/logic-linear/#FocProSea), §2.2, Focused proofs. Di Cosmo and Miller contrast the resource split for tensor with shared contexts for additive conjunction.
- [Lecture Notes on Linear Logic](https://www.cs.cmu.edu/~fp/courses/15317-s23/lectures/24-linear.pdf), §§2–3, Linear Sequent Calculus and Connectives of Linear Logic. Pfenning gives the single-conclusion formulation with atomic identity and multiset contexts.

## Compare

[Two buttons and a stage curtain](curtain-nmms.md) · [Single and multiple conclusions in sequent calculus](sequent.md) · [Substructural logics and the Lambek calculus](logic-substructural.md) · [Relevance logic](logic-relevance.md) · [Connexive logic](logic-connexive.md)
