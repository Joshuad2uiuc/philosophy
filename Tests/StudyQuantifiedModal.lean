module

import Philosophy.Logic.Studies.QuantifiedModal

namespace StudyQuantifiedModalTests

open Philosophy.Logic.Studies.QuantifiedModal
open Philosophy.Arguments.Ontological.ScottKB
open Philosophy.Arguments.Ontological.ScottKB.Varying

/-- Both schemes hold despite different populations at the two
worlds, since no edge connects them. -/
example : Barcan Eq population ∧ ConverseBarcan Eq population ∧
    ¬population true false ∧ population true true := by
  have laws := (both_iff Eq population).mpr (by rintro _ _ rfl _; exact Iff.rfl)
  exact ⟨laws.1, laws.2, varying_model.2.2⟩

/-- Mark the two worlds as connected by the growing edge. A predicate
holding only of the first individual now witnesses a failed Barcan instance. -/
example (p : Property Bool Bool) (hp : ∀ x v, p x v ↔ x = false) :
    allAt population (fun x => box Tests.directed (p x)) false ∧
      ¬box Tests.directed (allAt population p) false := by
  constructor
  · intro x hx v _
    exact (hp x v).mpr (by simpa [population] using hx)
  · intro h
    exact Bool.false_ne_true ((hp true true).mp
      (h true (Or.inl rfl) true (Or.inr rfl))).symm

/-- In reverse, even the true claim that every local object exists there
cannot be applied at the destination to every source individual. -/
example : box backward (allAt population population) true ∧
    ¬allAt population (fun x => box backward (population x)) true := by
  exact ⟨fun _ _ _ h => h,
    fun h => varying_model.2.2.1 (h true (Or.inr rfl) false (Or.inl rfl))⟩

/-- A local candidate in the disconnected Scott model. -/
example : exAt population (fun x => dia Eq (G localChoice x)) false := by
  have sc := varying_model.1
  exact present_candidate sc.a1a sc.a2 sc.a3 (by rintro _ _ rfl _ h; exact h) false

end StudyQuantifiedModalTests
