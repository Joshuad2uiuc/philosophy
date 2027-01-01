[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Indeterminacy.lean) · [Client tests](../../Tests/StudyIndeterminacy.lean) · [Assumptions](../../Catalog/logics/studies/readings/future-contingents.json)

# Future contingents in branching time

**When is a prediction true if more than one future is open?**

Each day after a peaceful day zero can bring a sea battle or peace. Histories through today agree up to and including today. Ockhamist evaluation follows one history, supervaluation checks the whole formula on every such history, and the Peircean rule checks every continuation at each tomorrow operator.

## Can tomorrow’s sea battle have a definite truth value on each history and remain unsettled today?

Yes. Keep the whole past and present fixed and change tomorrow alone. The prediction is true on one continuation and false on the other, so it is neither supertrue nor superfalse.

[`Time.open_tomorrow`](../../Philosophy/Logic/Studies/Indeterminacy.lean#L231) · [Record](../../Catalog/logics/studies/results/future-contingents-time-open-tomorrow.json)

## Does ‘battle tomorrow or peace tomorrow’ say the same as ‘tomorrow, battle or peace’?

Every history verifies the first disjunction, making it supertrue. On the Peircean reading each separate prediction fails because neither outcome is inevitable. The shared tomorrow operator succeeds because every continuation supplies one outcome.

[`Time.future_disjunction`](../../Philosophy/Logic/Studies/Indeterminacy.lean#L248) · [Record](../../Catalog/logics/studies/results/future-contingents-time-future-disjunction.json)

## After a battle today, does ‘yesterday it was going to happen the next day’ hold?

On all histories through today, the past shift followed by the future shift recovers today’s outcome. The Peircean reading reopens yesterday’s peaceful alternative, so the prediction fails even after battle.

[`Time.retrospective`](../../Philosophy/Logic/Studies/Indeterminacy.lean#L264) · [Record](../../Catalog/logics/studies/results/future-contingents-time-retrospective.json)

## Scope

This full binary tree has one event and one-day shifts. No history is privileged. The retrospective example uses a past tense operator without a separate predicate of truth.

## Sources and credit

- [SEP · Future Contingents](https://plato.stanford.edu/entries/future-contingents/#PriOckSol), §5.1, Prior’s Ockhamist Solution. Peter Øhrstrøm and Per Hasle explain Arthur Prior’s reconstruction of evaluation at a moment relative to a chronicle. We use fixed one-day shifts.
- [SEP · Future Contingents](https://plato.stanford.edu/entries/future-contingents/#PeiSol), §4.2, The Peircean Solution. Prior’s first Peircean interpretation requires the predicted event along every chronicle through the moment of prediction.
- [SEP · Future Contingents](https://plato.stanford.edu/entries/future-contingents/#SupThe), §5.4, The Supervaluationist Theory. Øhrstrøm and Hasle discuss Richmond Thomason’s account of future excluded middle when both predictions are indeterminate.
- [Truth After the Fact in Indeterminist Tense Logic](https://web.eecs.umich.edu/~rthomaso/documents/indeterminism/indettns.pdf), §2, Definition 2.3 and §3, Object-level truth in indeterminist tense logic. Thomason defines satisfaction at a moment by agreement across histories and distinguishes this rule from adding a truth operator to the language.

## Compare

[A lookout today and a sea battle tomorrow](battle-fde.md) · [Temporal logic on runs and branching trees](logic-temporal.md)
