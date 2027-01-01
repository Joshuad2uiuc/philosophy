[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Norms.lean) · [Client tests](../../Tests/StudyNorms.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-normative.json)

# What valid arguments require of believers

**If I accept the premises of a valid argument, must I believe its conclusion?**

Propositional validity stays classical. Each profile records acceptance, rejection or suspension for each formula. An obligation holds across every permitted profile at one time, with at least one profile permitted.

## A sensor reportedly fired. If it fired, the alarm sounded. Must someone accepting both premises believe the alarm sounded?

The narrow rule would require that belief, so this assessment fails it. The wide rule holds here and allows two responses. One accepts the premises and conclusion together. The other suspends judgment on the report and rejects the conclusion.

[`Alarm.withdrawal`](../../Philosophy/Logic/Studies/Norms.lean#L97) · [Record](../../Catalog/logics/studies/results/logic-normative-alarm-withdrawal.json)

## If both premises are required, can someone suspend judgment about the alarm?

The wide prohibition on rejecting the conclusion permits suspension. The positive obligation to accept the conclusion rules it out. A profile that keeps both premises but withholds judgment separates the rules.

[`Alarm.suspension`](../../Philosophy/Logic/Studies/Norms.lean#L120) · [Record](../../Catalog/logics/studies/results/logic-normative-alarm-suspension.json)

## Suppose someone accepts both the sensor report and its negation. Does that require believing the alarm sounded?

Classical logic makes every claim follow from those premises. Applying the narrow obligation to every conclusion would demand acceptance of everything. In the model every permitted profile follows the wide rule for every argument, yet some accept the alarm claim and others reject it.

[`alarm_conflict`](../../Philosophy/Logic/Studies/Norms.lean#L170) · [Record](../../Catalog/logics/studies/results/logic-normative-alarm-conflict.json)

## Scope

The choice of permitted profiles is an input. These comparisons leave open which attitudes are rational and how a person should revise a belief over time.

## Sources and credit

- [SEP · The Normative Status of Logic](https://plato.stanford.edu/entries/logic-normative/#Obje), §3.1, The objections, item 1. Florian Steinberger presents Gilbert Harman’s objection that giving up a premise can be rational even when the inference is valid.
- [SEP · The Normative Status of Logic](https://plato.stanford.edu/entries/logic-normative/#BridPrin), §4, Bridge principles. Steinberger explains the scope and polarity of obligations and distinguishes simultaneous constraints on belief from instructions to change beliefs.
- [In What Sense (If Any) Is Logic Normative for Thought?](https://fitelson.org/epistemology/macfarlane_2004.pdf), Table 1, p. 7, and discussion on pp. 8–9. MacFarlane supplies the candidate principles Co+, Wo+ and Wo−. The models of permitted attitudes and the alarm examples are our applications.

## Compare

[Informal logic of appeals to expert opinion](logic-informal.md) · [Dignāga’s wheel of reasons](logic-india.md)
