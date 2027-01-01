[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Types.lean) · [Client tests](../../Tests/StudyTypes.lean) · [Assumptions](../../Catalog/logics/studies/readings/type-theory-intuitionistic.json)

# Intuitionistic type theory

**What can we compute from a proof that each input has an answer, and what does the program still have to respect?**

A dependent function supplies a pair for each input. The pair contains an answer and evidence indexed by that answer. Projecting the answers produces a function and projecting the evidence certifies that same function.

## What does the division proof return for 17 divided by 5?

The extracted program returns 3 and a remainder of 2 with evidence for the equation. For every positive divisor the quotient brackets the dividend between consecutive multiples. A zero divisor leaves no possible bounded remainder.

[`Dependent.division_boundary`](../../Philosophy/Logic/Studies/Types.lean#L155) · [Record](../../Catalog/logics/studies/results/type-theory-intuitionistic-dependent-division-boundary.json)

## If the input is known only up to parity, must the program give the same answer on 0 and 2?

No. Asking for a number of matching parity allows either the input itself or its remainder modulo two. Only the second program gives the same answer on every pair of equivalent inputs.

[`Dependent.parity_boundary`](../../Philosophy/Logic/Studies/Types.lean#L186) · [Record](../../Catalog/logics/studies/results/type-theory-intuitionistic-dependent-parity-boundary.json)

## When do equivalent inputs force the extracted function to agree?

If evidence for an answer transfers between equivalent inputs and each input permits only one answer, the projected choices coincide.

[`Dependent.unique_choice`](../../Philosophy/Logic/Studies/Types.lean#L174) · [Record](../../Catalog/logics/studies/results/type-theory-intuitionistic-dependent-unique-choice.json)

## Scope

This shallow Martin-Löf fragment uses Lean’s dependent types, an indexed equation certificate and Lean proof objects for numerical bounds. The parity example tests two actual programs and leaves the general status of extensional choice open.

## Sources and credit

- [SEP · Intuitionistic Type Theory](https://plato.stanford.edu/entries/type-theory-intuitionistic/#IntuTypeTheoNewWayLookLogi), §2.1.2, division theorem and its proof object. Peter Dybjer and Erik Palmgren explain how a constructive proof of division returns quotient, remainder and evidence. Our program uses a successor to encode a positive divisor.
- [SEP · Intuitionistic Type Theory](https://plato.stanford.edu/entries/type-theory-intuitionistic/#AxioChoiTheo), §3.8, The Axiom of Choice is a Theorem. Dybjer and Palmgren present the dependent choice function obtained by projection and explain the separate question of respect for equivalence relations.
- [100 years of Zermelo’s axiom of choice](https://archive-pml.github.io/martin-lof/pdfs/One-hundred-years-of-Zermelo-s-axiom-of-choice-what-was-the-problem-with-it-2009.pdf), p. 11 of the linked text, discussion of AC!. Martin-Löf explains why uniqueness can restore extensionality. The proof here specializes to ordinary equality of outputs.

## Compare

[Combinatory logic with S and K](logic-combinatory.md) · [The lambda calculus](lambda-calculus.md) · [Church’s simple type theory](type-theory-church.md)
