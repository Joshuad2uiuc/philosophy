module

import Philosophy.Examples.Paradox

namespace ParadoxExamplesTests
open Philosophy.Examples.Paradox
open Philosophy.Logic.Bilateral

/- Transparency and LP give both signs to this name, while even a sentence in
the same graph can fail to be designated. -/
example :
    Philosophy.Connections.Liar.Solution id
      Philosophy.Arguments.Liar.Reconstruction.dialogue Liar.assignment ∧
    Holds Liar.assignment (Liar.sentence.conj Liar.sentence.neg) ∧
    ¬Holds Liar.assignment Liar.teller := by
  obtain ⟨s, yes, no, other⟩ := Liar.nontrivial
  exact ⟨s, (holds_conj ..).mpr ⟨yes, no⟩, other⟩

example :
    (eval Liar.assignment Liar.sentence.neg).positive = true ∧
    (Liar.absence (eval Liar.assignment Liar.sentence)).positive = false ∧
    ¬ ∃ e, e = Liar.absence e :=
  ⟨rfl, rfl, Liar.no_absence_fixed_point⟩

/- The diagonal permits a glut while the loop object fails membership in
Russell's class. -/
open Russell.Object

example :
    Holds Russell.membership (.atom (russell, russell)) ∧
    Holds Russell.membership (.neg (.atom (russell, russell))) ∧
    ¬Holds Russell.membership (.atom (loop, russell)) := by
  have diag := Russell.diagonal Russell.model.1 Russell.model.2
  exact ⟨congrArg Evidence.positive diag, congrArg Evidence.negative diag, Bool.false_ne_true⟩

example {D : Type} (r : D) :
    ¬ ∃ v, Admissible Bivalent v ∧ Russell.Clause v r := by
  rintro ⟨v, h, clause⟩
  exact Russell.no_bivalent_diagonal clause (h (r, r))

/- The very countermodel to disjunctive syllogism designates the added check. -/
open Parcel

example :
    Models LP reports conflicting ∧ Holds conflicting (north.conj north.neg).neg ∧
    ¬ Holds conflicting south :=
  ⟨counterexample.models, valid_iff.mp (check_valid north) _ counterexample.models.admissible,
    counterexample.fails⟩

example : ¬ Entails LP reports south :=
  fun h => check_fails ((check_redundant reports north south).mpr h)

example : Holds corrected south ∧ ¬(eval corrected south).Consistent :=
  ⟨of_consistent repaired.1 repaired.2.1,
    fun c => c ⟨repaired.2.2.1, repaired.2.2.2⟩⟩

end ParadoxExamplesTests
