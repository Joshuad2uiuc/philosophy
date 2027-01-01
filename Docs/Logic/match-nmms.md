[Logic](../Logic.md) · [Worked examples](../LogicExamples.md) · [Lean module](../../Philosophy/Examples/Reasons.lean) · [Client tests](../../Tests/ReasonsExamples.lean) · [Assumptions](../../Catalog/logics/studies/readings/match-nmms.json)

# A match that got wet

**Can more evidence first defeat a prediction and then restore it?**

Consider one match and one proposed strike. Our table says when striking supports ignition. Hlobil’s NMMS calculus lets us express this support as a conditional while keeping the other evidence in view.

## When can we say that the match will light if struck?

With no reports, the prediction is licensed. A soaking report defeats it. A report of drying after the soaking and before the strike restores it, even with the soaking still on record. A drying report alone also leaves the conditional licensed.

[`Match.defeat_and_recovery`](../../Philosophy/Examples/Reasons.lean#L76) · [`Match.forecast_iff`](../../Philosophy/Examples/Reasons.lean#L71) · [`Match.strike_table`](../../Philosophy/Examples/Reasons.lean#L64) · [`conditional_iff`](../../Philosophy/Examples/Reasons.lean#L28) · [Record](../../Catalog/logics/studies/results/match-nmms-match-defeat-and-recovery.json)

## Does putting the history into the ‘if’ clause change the verdict?

No. A conditional that mentions striking and prior soaking fails. Adding subsequent drying before the strike makes the fuller conditional derivable without any separate reports.

[`Match.explicit_histories`](../../Philosophy/Examples/Reasons.lean#L86) · [Record](../../Catalog/logics/studies/results/match-nmms-match-explicit-histories.json)

## If the match was soaked and then dried, can we conclude it lights?

No. Drying restores the link between striking and lighting. The two reports still give us no strike.

[`Match.drying_alone`](../../Philosophy/Examples/Reasons.lean#L109) · [Record](../../Catalog/logics/studies/results/match-nmms-match-drying-alone.json)

## Scope

The table stipulates which reports count as reasons. A missing report leaves a fact open. The example makes no claim about how reliably real matches ignite.

## Sources and credit

- [SEP · Non-monotonic Logic](https://plato.stanford.edu/entries/logic-nonmonotonic/#DealDynaDefeReas), §1, Dealing with the dynamics of defeasible reasoning. Christian Strasser and G. Aldo Antonelli explain how new information can warrant withdrawing an inference. The match and its evidence table are our example.
- [Reasons for Logic, Logic for Reasons](https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%203.pdf#page=7), Chapter 3, §§3.1.2–3.1.3, pp. 109–110 and 114–115, rules R→ and L∧, conditions DD and AA. Ulf Hlobil gives the NMMS rules for expressing an inference as a conditional and grouping premises into a conjunction. Invertibility lets us check the original support in each direction.

## Compare

[Input/output logics](input-output.md) · [Deontic logic and contrary-to-duty obligations](logic-deontic.md) · [Is the book on the shelf?](library-nmms.md) · [Two buttons and a stage curtain](curtain-nmms.md) · [Preferential and ranked nonmonotonic logic](logic-nonmonotonic.md) · [Reiter’s default logic](reiter.md)
