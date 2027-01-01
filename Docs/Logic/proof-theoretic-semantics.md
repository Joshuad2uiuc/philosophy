[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Harmony.lean) · [Client tests](../../Tests/StudyHarmony.lean) · [Assumptions](../../Catalog/logics/studies/readings/proof-theoretic-semantics.json)

# Proof-theoretic semantics and harmony

**How much information should we be able to extract from a connective defined by its introduction rule?**

A binary connective has one introduction rule specifying which inputs are needed. Each elimination selects one side. We test whether proofs can avoid immediate introduction and elimination detours and whether projections from the compound supply enough to rebuild it.

## What happens if we build a conjunction and immediately ask for one side?

We can return the corresponding input proof directly. This works even inside nested proofs. Conversely, projecting both sides from a given conjunction supplies everything needed to introduce it again.

[`conjunction_harmony`](../../Philosophy/Logic/Studies/Harmony.lean#L171) · [Record](../../Catalog/logics/studies/results/proof-theoretic-semantics-conjunction-harmony.json)

## Can Prior’s tonk turn a proof of A into a proof of an unrelated B?

Yes. Introduce A tonk B from A alone and project B. For two distinct atoms with only A assumed, there is no normal proof of B. The detour supplies something unavailable from the original assumption.

[`tonk_detour`](../../Philosophy/Logic/Studies/Harmony.lean#L186) · [Record](../../Catalog/logics/studies/results/proof-theoretic-semantics-tonk-detour.json)

## If we keep both inputs for conjunction but remove the right projection, is the remaining rule harmonious?

It passes the reduction test and fails the expansion test. Every remaining projection returns a supplied input, yet the left projection alone cannot recover the right input needed to rebuild the compound.

[`left_only_gap`](../../Philosophy/Logic/Studies/Harmony.lean#L195) · [Record](../../Catalog/logics/studies/results/proof-theoretic-semantics-left-only-gap.json)

## Scope

The criteria are exact for this family with two atoms, reusable assumptions and arbitrary nesting. The normalizer finds a normal proof. Termination of every possible reduction sequence and other accounts of harmony remain open here.

## Sources and credit

- [SEP · Proof-Theoretic Semantics](https://plato.stanford.edu/entries/proof-theoretic-semantics/#InvePrinHarm), §2.2.1, Inversion principles and harmony. Peter Schroeder-Heister explains Gentzen’s account of introduction rules and Prawitz’s proposal that the immediate elimination of an introduced connective should be avoidable.
- [SEP · Sentence Connectives in Formal Logic](https://plato.stanford.edu/entries/connectives-logic/#RulCon), §3, Rules and Connectives, discussion of tonk. Lloyd Humberstone gives Arthur Prior’s introduction from the first argument and elimination to the second, along with their effect on previously unrelated claims.
- [Lecture Notes on Harmony](https://www.cs.cmu.edu/~emc/15414-s14/lecture/ConstructiveLogic2009.pdf#page=16), pp. L3.1–L3.2, local soundness, local completeness and conjunction. Pfenning distinguishes local reductions from expansions. His conjunction example motivates checking both directions and varying the available projections independently.

## Compare

[Natural deduction](natural-deduction.md) · [Single and multiple conclusions in sequent calculus](sequent.md)
