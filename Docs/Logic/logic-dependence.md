[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Teams.lean) · [Client tests](../../Tests/StudyTeams.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-dependence.json)

# Dependence logic

**When does one column of a table determine another?**

A team is a set of assignments. Agreement on the key must force agreement on the dependent value. Disjunction covers the team with two possibly overlapping subteams. An existential step supplies at least one new value per row.

## Will merging two consistent course schedules preserve one room per course?

It can fail. Course 7 has room 101 on one schedule and 202 on the other. Each schedule satisfies the dependence on its own.

[`schedule_conflict`](../../Philosophy/Logic/Studies/Teams.lean#L55) · [Record](../../Catalog/logics/studies/results/logic-dependence-schedule-conflict.json)

## Can a disjunction of two copies of the constancy condition hold on a changing column?

Yes. The column containing 0 and 1 splits into constant subteams even though the whole column varies. Adding 2 makes such a split impossible.

[`split_boundary`](../../Philosophy/Logic/Studies/Teams.lean#L89) · [Record](../../Catalog/logics/studies/results/logic-dependence-split-boundary.json)

## Can a new column record whether two bits differ while depending only on the first?

Exactly when the first bit already determines the second. Complementary pairs pass. Including both second-bit values for a fixed first bit defeats the requirement.

[`parity_dependency`](../../Philosophy/Logic/Studies/Teams.lean#L144) · [Record](../../Catalog/logics/studies/results/logic-dependence-parity-dependency.json)

## Scope

These are semantic operations on fixed sets of columns, with existential extension only by a fresh variable. The examples do not implement the full syntax.

## Sources and credit

- [SEP · Dependence Logic](https://plato.stanford.edu/entries/logic-dependence/#TeamSema), §2, Team semantics, clauses for dependence, disjunction and existential quantification. Pietro Galliani presents team semantics, tracing it to Wilfrid Hodges, and explains functional dependence in Jouko Väänänen’s logic.
- [Upwards Closed Dependencies in Team Semantics](https://arxiv.org/pdf/1305.4288#page=2), pp. 94–95, TS-∨, TS-∃, TS-fdep and TS-const. The team rules and the distinction between restriction and union motivate the table tests.

## Compare

[Independence friendly logic](logic-if.md) · [Semantic evaluation games](logic-games.md)
