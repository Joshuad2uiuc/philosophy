[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Deduction.lean) · [Client tests](../../Tests/StudyDeduction.lean) · [Assumptions](../../Catalog/logics/studies/readings/natural-deduction.json)

# Natural deduction

**What remains available when a subproof closes?**

Proof trees record their open assumptions. A temporary premise enters the context for a subproof. Implication introduction and reasoning by cases discharge such premises. Soundness connects every derivation to persistent Kripke models.

## Can a proof of q under a temporary assumption p be recovered after discharge?

Closing the proof gives p → q under the remaining assumptions. To recover q, bring that conditional into the context containing p and apply it there.

[`discharge`](../../Philosophy/Logic/Studies/Deduction.lean#L84) · [Record](../../Catalog/logics/studies/results/natural-deduction-discharge.json)

## Either sensor fired. Can we infer that the alarm sounded?

Yes if each sensor triggers the alarm. The two subproofs end with the same conclusion. Remove the second wiring rule and the second sensor alone can fire in silence.

[`alarm`](../../Philosophy/Logic/Studies/Deduction.lean#L90) · [Record](../../Catalog/logics/studies/results/natural-deduction-alarm.json)

## Can we run contraposition in both directions?

From p → q, assume ¬q and then p. The resulting contradiction lets us discharge both assumptions to get ¬q → ¬p. The converse fails when p holds now and q arrives only on both later branches.

[`contraposition`](../../Philosophy/Logic/Studies/Deduction.lean#L104) · [Record](../../Catalog/logics/studies/results/natural-deduction-contraposition.json)

## Scope

This is one intuitionistic propositional calculus with reusable assumptions. We leave normalization and the distinct rules of classical systems open.

## Sources and credit

- [SEP · Natural Deduction Systems in Logic](https://plato.stanford.edu/entries/natural-deduction/#GentJask), §2.1, Gentzen and Jaśkowski. Francis Jeffry Pelletier and Allen Hazen describe the early proof systems of Gerhard Gentzen and Stanisław Jaśkowski.
- [SEP · Natural Deduction Systems in Logic](https://plato.stanford.edu/entries/natural-deduction/#ModeVersJaskMeth), §2.2, Modern Versions of Jaśkowski’s Method. Pelletier and Hazen distinguish rules using previous formulas from rules using subproofs. We encode the latter by changing the list of open assumptions.
- [SEP · Intuitionistic Logic](https://plato.stanford.edu/entries/logic-intuitionistic/#AlteFormDeduTheo), §2.2, Alternative formalisms, and the deduction theorem. Joan Moschovakis relates implication introduction to the deduction theorem. Here we prove both directions for propositional proof trees.
- [Investigations into Logical Deduction](https://sites.pitt.edu/~rbrandom/Courses/2022%20Phil%20of%20Language/Reasons%20texts/Gentzen%20Investigations%20Into%20Logical%20Deduction.pdf), Part I, §3 on NJ inference figures in the natural deduction section, pp. 293–294. Gentzen explains which assumptions remain after implication introduction and reasoning by cases. We track this dependency using lists and prove weakening.

## Compare

[Single and multiple conclusions in sequent calculus](sequent.md) · [Proof-theoretic semantics and harmony](proof-theoretic-semantics.md) · [Dialogical logic with one challenge per statement](logic-dialogical.md)
