# Reasons for and against a claim

Suppose the people who use a vocabulary already recognize that p supports q. Can they express that relation by saying **if p, then q** without changing which of their original claims follow from which others? This is a test of logical expressivism.

[Brandom, chapter 2, pp. 55–56 and 67][brandom] distinguishes two ways a claim can bear on another. Write `Γ ⇒ Δ` for a derivable sequent with premises on the left and conclusions on the right. Either side may be empty. Here are [Hlobil’s two tests, chapter 3, pp. 103–104 and 115][conditions].

| Question | Sequent to test | What the connective expresses |
| --- | --- | --- |
| Does adding A to Γ give a reason **for** B? | `Γ, A ⇒ B` | `Γ ⇒ A → B` |
| Does Γ give a reason **against** A? | `Γ, A ⇒ ∅` | `Γ ⇒ ¬A` |

Each row works both ways (`imp_right_iff` and `neg_right_iff`). Failure to support A leaves open whether Γ rules A out. Even a reason against A leaves a choice about which commitment to reconsider.

## Why a third premise?

[The calculus](../Philosophy/Logic/Reasons/NMMS.lean) implements [NMMS, pp. 108–111][nmms], a nonmonotonic calculus that allows several conclusions. Its axioms are exactly the sequents licensed by a supplied atomic relation. Finite sets ignore order and repetition. Adding a *different* premise can defeat an inference.

Take the [proof tree on p. 110][tree]. The sequent `∅ ⇒ ((p ∧ r) ∨ s) → q` is derivable exactly when the base licenses all three of its leaves.

- `p, r ⇒ q`
- `s ⇒ q`
- `p, r, s ⇒ q`

The first two alternatives can each support q while their combination defeats it. `tree_iff` establishes the equivalence. Left disjunction, left conditional and right conjunction all test both contributions together as well as separately.

[Our test of left conditional](../Philosophy/Logic/Reasons/Controls.lean) isolates the problem. Suppose `∅ ⇒ a` and `b ⇒ ∅` hold. Can we infer `a → b ⇒ ∅`? The rule also needs `b ⇒ a`. The two-atom base in `third_required` licenses the first two sequents while refusing the third and the proposed conclusion.

## What changes with more information?

Hlobil’s [base T on p. 118][base] is a separate example. It admits every sequent with an atom on both sides (*Containment*) plus five further sequents. In T, `p ⇒ q` holds but `p, r ⇒ q` fails. So arbitrary **Weakening** fails. Also `p, q ⇒ v` holds but `p ⇒ v` fails. **Mixed-Cut** would let us use the first inference to discharge q in the second, losing that distinction.

In the same example, `s, t ⇒ ∅` says that being a triangle counts against having an angle sum greater than two right angles. Specifying a spherical triangle defeats that incompatibility. T stipulates these judgments. `Toy.explicit` expresses all five extra entries as formulas derivable from no premises. `Toy.nonpersistent` shows why one of them, `p → q`, ceases to follow when r is added.

There is a connection between the two failures. Assuming Containment and excluding `∅ ⇒ ∅`, Mixed-Cut entails Weakening (`weakening_of_mixed_cut`). A separate base refutes the converse. The [tests](../Tests/Reasons.lean) show why excluding the empty sequent matters.

## Why restrict the interpretations?

[Implication-space semantics](../Philosophy/Logic/Reasons/Space.lean) gives each atom two families of candidate sequents, one for each side. A family’s *range* consists of the additions under which all its candidates become or stay good. Families with the same range play the same role. Lean checks that both operations on roles respect this equivalence. **Adjunction** takes every pair of candidates across the families and unites their premises and conclusions. **Symjunction** pools the families.

Suppose [Hlobil’s chapter 5, Definitions 66–70, pp. 215–218][roles] allow any pair of families to interpret an atom. Our example `unrestricted_failure` assigns A a premise family with two candidates, `a ⇒ ∅` and `b ⇒ ∅`. Each is good alone, but `a, b ⇒ ∅` is bad. A set of premises counts A only once in `A, A ⇒ ∅`. Yet interpreting `A ∧ A ⇒ ∅` by adjunction tests the bad combination too. This reading loses a derivable sequent even though the interpretation validates every atomic axiom.

Our reconstruction requires **closure under binary union** within each family assigned to an atom. This makes self-adjunction harmless (`Family.join_idem`). The converse at the level of roles is our `closed_representative_iff`. Whenever adjoining a family to itself preserves its range, some family with that range is closed under binary union. This criterion leaves open which assignments Hlobil intended to allow. [Brown, §4, Lemma 4.2][brown] gives a related algebraic precedent. His join of idempotents also includes the combined case.

## What Lean checks

An interpretation *fits* when it honors every base sequent. `fit_iff` proves a version of [Theorem 76, p. 222][models] for the class just specified. Derivability coincides with validity in all fit interpretations of that class. The canonical interpretation gives each signed atom just itself as a candidate. `derives_iff` reduces any derivability question to tests of its canonical candidates. `conservative` recovers the exact original relation on atoms. All three declarations are in `Philosophy.Logic.Reasons`.

The code covers all eight rules for finite propositional sequents and proves each invertible. The set of atoms and each candidate family may be infinite. Our definition allows arbitrary goodness predicates, relaxing the assumptions on p. 212 that bearers exist, the empty candidate is bad and the greatest candidate is good. The interpretation restriction above is an additional premise. The account of discursive practice, truthmakers and the noncontractive calculus remain outside this fragment.

## Sources and credit

[Hlobil and Brandom, *Reasons for Logic, Logic for Reasons*][book], Routledge, first edition dated 2025. The [preface, pp. xi–xii][preface] credits Daniel Kaplan with foundational work on multiple conclusions and implication spaces. Relevant precedents are [Hlobil’s NMM][nmm], [Kaplan’s multiset calculus][kaplan] and [his dissertation, Appendix A.2][diss]. The [catalog](../Catalog/logics/reasons/) records the readings, assumptions and theorem names. OpenAI Codex agents researched the passages, wrote the Lean code and documentation, and challenged the reconstruction. Independent human review remains open.

[book]: https://doi.org/10.4324/9781003330141
[preface]: https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Front%20Matter.pdf#page=11
[brandom]: https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%202.pdf#page=13
[conditions]: https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%203.pdf#page=13
[nmms]: https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%203.pdf#page=7
[tree]: https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%203.pdf#page=8
[base]: https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%203.pdf#page=16
[roles]: https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=6
[models]: https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=13
[nmm]: https://philarchive.org/archive/HLOANS
[kaplan]: https://sites.pitt.edu/~rbrandom/Courses/2022%20Phil%20of%20Language/Reasons%20texts/Kaplan-Paper-Logica2017.pdf#page=5
[diss]: https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Kaplan_Dissertation_Final%20ETD.pdf#page=241
[brown]: https://arxiv.org/pdf/2605.24796#page=9
