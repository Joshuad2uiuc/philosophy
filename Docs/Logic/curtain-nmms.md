[Logic](../Logic.md) · [Worked examples](../LogicExamples.md) · [Lean module](../../Philosophy/Examples/Reasons.lean) · [Client tests](../../Tests/ReasonsExamples.lean) · [Assumptions](../../Catalog/logics/studies/readings/curtain-nmms.json)

# Two buttons and a stage curtain

**If each button starts the motor, why might ‘raise or lower was pressed’ fail to establish motion?**

Assume the curtain has power. Each button separately supports motion on all three control panels. The word ‘or’ allows both buttons to be pressed together. Only the evidence about that joint press changes between panels.

## Which cases must support motion when the operator reports pressing at least one button?

Exactly three checks are needed with power present. Raising must support motion, lowering must support motion, and pressing both must support motion. The first two checks pass on every panel.

[`Curtain.three_cases`](../../Philosophy/Examples/Reasons.lean#L220) · [`Curtain.separate_presses`](../../Philosophy/Examples/Reasons.lean#L234) · [Record](../../Catalog/logics/studies/results/curtain-nmms-curtain-three-cases.json)

## Does an undocumented joint press have the same effect on reasoning as a safety interlock?

Both block the inference from ‘raise or lower’ to motion. Only the interlock supports a definite conclusion of no motion when both are pressed. A third panel gives one button priority, so even a joint press supports motion and the inference succeeds.

[`Curtain.panel_iff`](../../Philosophy/Examples/Reasons.lean#L241) · [`Curtain.repair`](../../Philosophy/Examples/Reasons.lean#L250) · [`Curtain.motor_table`](../../Philosophy/Examples/Reasons.lean#L205) · [Record](../../Catalog/logics/studies/results/curtain-nmms-curtain-panel-iff.json)

## Can we drop the power premise once the panel gives one button priority?

No. The priority rule settles simultaneous presses. Without the power premise, even the raise button by itself lacks the required support for motion.

[`Curtain.power_required`](../../Philosophy/Examples/Reasons.lean#L255) · [Record](../../Catalog/logics/studies/results/curtain-nmms-curtain-power-required.json)

## Scope

The panels are invented examples of inference in NMMS. The conclusion concerns motion alone, so the proof leaves its direction open.

## Sources and credit

- [SEP · Non-monotonic Logic](https://plato.stanford.edu/entries/logic-nonmonotonic/#DealDynaDefeReas), §1, Dealing with the dynamics of defeasible reasoning. Christian Strasser and G. Aldo Antonelli introduce the possibility that adding a premise defeats an inference. Here the extra premise reports a second button press.
- [Reasons for Logic, Logic for Reasons](https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%203.pdf#page=7), Chapter 3, §§3.1.2–3.1.3, pp. 109–110 and 115, rule L∨, proof tree and invertibility. Ulf Hlobil’s rule for disjunction among premises tests each alternative separately and both together. Invertibility makes all three tests necessary.

## Compare

[A match that got wet](match-nmms.md) · [Is the book on the shelf?](library-nmms.md) · [Single and multiple conclusions in sequent calculus](sequent.md) · [Linear logic](logic-linear.md)
