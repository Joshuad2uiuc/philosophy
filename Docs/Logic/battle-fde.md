[Logic](../Logic.md) · [Worked examples](../LogicExamples.md) · [Lean module](../../Philosophy/Examples/Information.lean) · [Client tests](../../Tests/InformationExamples.lean) · [Assumptions](../../Catalog/logics/studies/readings/battle-fde.json)

# A lookout today and a sea battle tomorrow

**Can the log settle a claim containing tomorrow’s forecast while the forecast itself stays open?**

The log affirms that a lookout was posted. The forecast concerns a sea battle tomorrow. In first-degree entailment (FDE), we test excluded middle by asking whether the record supports “P or not P” for a particular claim P.

## Does excluded middle for “a lookout was posted or there will be a battle” carry over to the battle?

No. An affirmative lookout entry supports the longer claim and hence excluded middle for it. Leave the forecast blank and neither the prediction nor its denial has support.

[`SeaBattle.open_future`](../../Philosophy/Examples/Information.lean#L254) · [`SeaBattle.from_log`](../../Philosophy/Examples/Information.lean#L248) · [Record](../../Catalog/logics/studies/results/battle-fde-seabattle-open-future.json)

## When does the record support “there will be a battle or there will be no battle”?

Whenever the forecast has at least one answer. Conflicting predictions also suffice, so this test cannot certify a unique answer.

[`SeaBattle.forecast_iff`](../../Philosophy/Examples/Information.lean#L260) · [Record](../../Catalog/logics/studies/results/battle-fde-seabattle-forecast-iff.json)

## What changes if we replace “or” with “and”?

With an uncontested yes for the lookout, “or” always gives a yes alone. With “and” the whole claim has exactly the forecast’s status, including a blank or a conflict.

[`SeaBattle.conjunction`](../../Philosophy/Examples/Information.lean#L268) · [`SeaBattle.compound`](../../Philosophy/Examples/Information.lean#L237) · [Record](../../Catalog/logics/studies/results/battle-fde-seabattle-conjunction.json)

## Scope

The gap represents a missing forecast in this example. The model has no temporal operators and makes no claim that Aristotle accepted gaps.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#ManyValuLogi), §3.6, Many-Valued Logics. Graham Priest, Koji Tanaka and Zach Weber present the Logic of Paradox (LP) and Dunn’s four-valued semantics for first-degree entailment (FDE).
- [Aristotle, On Interpretation, trans. E. M. Edghill](https://classics.mit.edu/Aristotle/interpretation.1.1.html), Chapter 9, closing discussion of the sea fight, 19a23–39. Aristotle distinguishes the necessity of the alternative from the necessity of a particular outcome. The lookout and forecast log are constructed examples.
- [SEP · Future Contingents](https://plato.stanford.edu/entries/future-contingents/#JanLukThrValSem), §4.1, Jan Łukasiewicz’s Three-valued Semantics. Peter Øhrstrøm and Per Hasle explain why an undetermined forecast raises a question about excluded middle. The four-valued test here uses FDE.

## Compare

[A disputed catalogue entry](catalogue-fde.md) · [Two reports of a train departure](dispatch-fde.md) · [Future contingents in branching time](future-contingents.md) · [Temporal logic on runs and branching trees](logic-temporal.md)
