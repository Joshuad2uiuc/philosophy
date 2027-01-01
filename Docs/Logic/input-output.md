[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Outputs.lean) · [Client tests](../../Tests/StudyOutputs.lean) · [Assumptions](../../Catalog/logics/studies/readings/input-output.json)

# Input/output logics

**If smoke requires an alarm and an alarm requires a call, does a report of smoke require a call?**

Smoke and heat each require an alarm. An alarm requires a call. Starting with the same three norms, out₁ applies the norms to the given facts and their logical consequences. The other operations add reasoning by cases (out₂), reuse of outputs as inputs (out₃) or both (out₄).

## When smoke is reported, must the alarm sound? Does the smoke itself become obligatory?

All four operations require the alarm. None makes smoke obligatory. Even an outcome with an alarm and a call but no smoke satisfies every response the norms can demand.

[`Fire.trigger`](../../Philosophy/Logic/Studies/Outputs.lean#L115) · [Record](../../Catalog/logics/studies/results/input-output-fire-trigger.json)

## The report says smoke or heat, without saying which. Is the alarm required?

Yes under out₂ and out₄. Each possible case triggers the alarm. Under out₁ and out₃ neither trigger follows from the report alone, so there is no duty to reuse.

[`Fire.disjunction`](../../Philosophy/Logic/Studies/Outputs.lean#L130) · [Record](../../Catalog/logics/studies/results/input-output-fire-disjunction.json)

## With smoke confirmed and the alarm status unknown, is a call required?

Yes under out₃ and out₄. They reuse the alarm obligation to trigger the call. Under out₁ and out₂ the facts still allow smoke with a silent alarm, so the call does not follow.

[`Fire.escalation`](../../Philosophy/Logic/Studies/Outputs.lean#L145) · [Record](../../Catalog/logics/studies/results/input-output-fire-escalation.json)

## Scope

The examples use all Boolean assignments to four independent claims. The rules generate duties from facts. They give no priority between conflicting norms and no interpretation of nested duties.

## Sources and credit

- [SEP · Deontic Logic](https://plato.stanford.edu/entries/logic-deontic/#JorgDileProcSemaForDeonLogi), §6.1, Jörgensen’s Dilemma and Procedural Semantics for Deontic Logic. Paul McNamara and Frederik Van De Putte explain how directed pairs of claims generate obligations through factual detachment.
- [Input/Output Logics](https://orbilu.uni.lu/bitstream/10993/26428/1/10.1.1.114.6153.pdf), §3.1, Examples 1 and 2, §4.1, basic output, and §5.1, reusable outputs. The four operations follow the authors’ semantic definitions. The fire alarm examples adapt their tests of whether inputs become outputs and whether disjunctive inputs suffice, then add a second duty to test reuse.

## Compare

[Deontic logic and contrary-to-duty obligations](logic-deontic.md) · [A match that got wet](match-nmms.md)
