[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Sequent.lean) · [Client tests](../../Tests/StudySequent.lean) · [Assumptions](../../Catalog/logics/studies/readings/sequent.json)

# Single and multiple conclusions in sequent calculus

**What changes when a proof may carry several alternative conclusions at an intermediate step?**

A sequent lists assumptions on the left and alternative conclusions on the right. The single-conclusion version allows at most one formula on the right throughout the derivation. Each version has rules for atoms, negation, conjunction and exchange, with cut available as an option.

## Can a proof of ¬¬p ⇒ p keep a single conclusion at every step?

No. The classical proof passes through ⇒ ¬p, p. For single conclusions, a two-stage interpretation preserves every rule, even cut. When p becomes true only later, ¬¬p holds already at the first stage but p does not. The other direction p ⇒ ¬¬p has a single-conclusion proof.

[`double_negation`](../../Philosophy/Logic/Studies/Sequent.lean#L307) · [Record](../../Catalog/logics/studies/results/sequent-double-negation.json)

## When may we erase an assumption from a classical proof?

We can always remove a duplicate while keeping one copy. Arbitrary deletion fails. From p, q we may infer p, but q alone allows a valuation with q true and p false.

[`contraction_boundary`](../../Philosophy/Logic/Studies/Sequent.lean#L290) · [Record](../../Catalog/logics/studies/results/sequent-contraction-boundary.json)

## Does cutting on a lemma such as p ∧ q let us prove more classical sequents?

No. A proof using cut makes its final sequent valid. Decomposing the formulas then yields a cut-free proof. At each atomic leaf some atom must occur on both sides, since otherwise making exactly the left atoms true would refute that leaf.

[`eliminate_cut`](../../Philosophy/Logic/Studies/Sequent.lean#L278) · [Record](../../Catalog/logics/studies/results/sequent-eliminate-cut.json)

## Scope

The cut elimination result covers the multiple-conclusion propositional fragment. It reconstructs a proof from validity and gives no bound on the size of that proof.

## Sources and credit

- [SEP · The Development of Proof Theory](https://plato.stanford.edu/entries/proof-theory-development/#NatDedSeqCal), §4, Natural deduction and sequent calculus. Jan von Plato explains Gerhard Gentzen's restriction on the number of conclusions and the role of cut in combining derivations.
- [SEP · The Development of Proof Theory](https://plato.stanford.edu/entries/proof-theory-development/#SeqCalLatDev), §7, Sequent Calculus, later developments and applications. Von Plato describes Oiva Ketonen's invertible rules. Our left conjunction rule exposes both conjuncts at once.
- [Investigations into Logical Deduction](https://logic-teaching.github.io/prop/texts/Gentzen%201969%20-%20Investigations%20into%20Logical%20Deduction.pdf), Section III, §§1–2, especially 1.21–1.22 and the Hauptsatz. Gentzen gives the structural rules, negation rules and cut elimination theorem. We use a smaller language and a semantic proof of cut elimination.

## Compare

[Two buttons and a stage curtain](curtain-nmms.md) · [Linear logic](logic-linear.md) · [Natural deduction](natural-deduction.md) · [Proof-theoretic semantics and harmony](proof-theoretic-semantics.md)
