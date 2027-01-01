[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Justification.lean) · [Client tests](../../Tests/StudyJustification.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-justification.json)

# Justification logic with explicit reasons

**Which conclusions does a particular piece of evidence support?**

In a single world, a reason supports a set of formulas. Application uses a supported implication and its premise. A sum carries the evidence of either input. Our generated models give each compound term exactly the support those operations require.

## How can a certificate that 12 divides 24 justify that 3 divides 24?

Apply a rule for passing from divisibility by 12 to divisibility by 6, then another from 6 to 3. The initial computation and rules are true, so every term generated from them supports only truths.

[`Divisibility.divides_twenty_four`](../../Philosophy/Logic/Studies/Justification.lean#L140) · [Record](../../Catalog/logics/studies/results/logic-justification-divisibility-divides-twenty-four.json)

## Can we add the two rules and apply the sum just once?

One use gives divisibility by 6. The second rule needs that intermediate result, so a second application is necessary in this model. Reversing the order of rule and argument also fails.

[`Divisibility.toolbox`](../../Philosophy/Logic/Studies/Justification.lean#L154) · [Record](../../Catalog/logics/studies/results/logic-justification-divisibility-toolbox.json)

## Does the right reason for a surname beginning with B establish that a mistaken identification is reliable?

No. The right reason settles the initial, making even the implication from mistaken support to that initial true. Withhold the right reason and a countermodel retains the mistaken support while making the initial false.

[`Russell.surname`](../../Philosophy/Logic/Studies/Justification.lean#L203) · [Record](../../Catalog/logics/studies/results/logic-justification-russell-surname.json)

## Scope

The negative examples use the least generated evidence sets. The general closure rules allow more evidence. We do not assume that every reason supports only truths, or that every axiom has a designated proof.

## Sources and credit

- [SEP · Justification Logic](https://plato.stanford.edu/entries/logic-justification/#BasiJustLogiMath), §2.2 Basic Justification Logic J₀. Sergei Artemov, Melvin Fitting and Thomas Studer introduce application and sum for explicit reasons.
- [SEP · Justification Logic](https://plato.stanford.edu/entries/logic-justification/#OntoTranSema), §3.5 Ontologically Transparent Semantics. Modular evaluations distinguish syntactic support for a formula from its truth.
- [SEP · Justification Logic](https://plato.stanford.edu/entries/logic-justification/#RussExamInduFact), §6 Russell’s Example, Induced Factivity. The authors analyze Russell’s surname case by removing the premise that supplies the correct reason.
- [The Logic of Justification](https://sartemov.ws.gc.cuny.edu/files/2014/01/RSL2008.pdf), §3.1 and §6.1, especially (12) and (18). Application and the analysis of the right and wrong reasons for believing the surname began with B.
- [Justifications, Ontology, and Conservativity](https://home.inf.unibe.ch/thomas.studer/papers/modularModels2.pdf), Definitions 3.3 and 3.4. Membership gives truth of a justification assertion. Factivity additionally requires truth of each supported formula.

## Compare

[Knowledge, belief and pooled information](logic-epistemic.md) · [Public announcement logic](dynamic-epistemic.md)
