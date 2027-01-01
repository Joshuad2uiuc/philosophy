[Logic](../Logic.md) · [Worked examples](../LogicExamples.md) · [Lean module](../../Philosophy/Examples/Information.lean) · [Client tests](../../Tests/InformationExamples.lean) · [Assumptions](../../Catalog/logics/studies/readings/dispatch-fde.json)

# Two reports of a train departure

**Does pooling two reports give the same information as joining them with “or”?**

Each report can support a claim, oppose it, do both or say nothing. Pooling keeps every sign of support or opposition. In first-degree entailment (FDE), “or” takes support from either side and opposition only from both.

## A conductor reports departure and a platform observer denies it. What does “or” lose?

It loses the denial. Pooling retains both answers, whereas “or” gives a yes alone. The two operations agree exactly when the reports agree on whether there is negative evidence.

[`Dispatch.merge_eq_disjunction_iff`](../../Philosophy/Examples/Information.lean#L171) · [`Dispatch.conflict`](../../Philosophy/Examples/Information.lean#L162) · [Record](../../Catalog/logics/studies/results/dispatch-fde-dispatch-merge-eq-disjunction-iff.json)

## Can we reverse both claims before pooling?

Yes. Negating swaps support and opposition. Pooling the two negated reports gives the same result as negating their pool. Negating an “or” instead joins the negated claims with “and”.

[`Dispatch.negation`](../../Philosophy/Examples/Information.lean#L156) · [Record](../../Catalog/logics/studies/results/dispatch-fde-dispatch-negation.json)

## Can pooling the individual facts erase evidence for a more complicated claim?

No. Every formula built with “and”, “or” and negation keeps any support or opposition it had in either report. The pool contains exactly the information needed to retain both records at each individual field.

[`Dispatch.preservation`](../../Philosophy/Examples/Information.lean#L183) · [`Dispatch.merge_below_iff`](../../Philosophy/Examples/Information.lean#L144) · [Record](../../Catalog/logics/studies/results/dispatch-fde-dispatch-preservation.json)

## Can the pool support a claim neither source supports alone?

Yes. The conductor reports departure but says nothing about the signal. The observer denies departure and reports green. The pool both supports and opposes “the train left and the signal was green”. Evaluating that claim separately and then pooling gives opposition alone.

[`Dispatch.combined`](../../Philosophy/Examples/Information.lean#L208) · [Record](../../Catalog/logics/studies/results/dispatch-fde-dispatch-combined.json)

## Scope

The records carry no ranking of sources. Keeping every report does not resolve which one to trust.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#ManyValuLogi), §3.6, Many-Valued Logics. Graham Priest, Koji Tanaka and Zach Weber present the Logic of Paradox (LP) and Dunn’s four-valued semantics for first-degree entailment (FDE).
- [Bilattices and the Semantics of Logic Programming](https://id144254.securedata.net/melvinfitting/bookspapers/pdf/papers/BilSemLP.pdf#page=4), §2, The Four Valued Case, author’s PDF pp. 3–4, Figure 1 and discussion of the two joins. Fitting explains Belnap’s separate orderings by information and by truth. Pooling in this example uses the information ordering.

## Compare

[A disputed catalogue entry](catalogue-fde.md) · [A lookout today and a sea battle tomorrow](battle-fde.md) · [Information flow through channels](logic-information.md)
