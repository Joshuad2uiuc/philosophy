module

import Philosophy.Logic.Studies.MinimalLP

namespace Tests.StudyMinimalLP
open Philosophy.Logic.Bilateral
open Philosophy.Logic.Studies.MinimalLP
open Reports Fault Formula

/-- Clients may check any Boolean consequence on this particular input. -/
example (p : Formula Fault) :
    Consequence initial p ↔ BooleanEntails initial p :=
  (classical_recovery ⟨ordinary,ordinary_model⟩).trans classical_iff_boolean

/-- The very valuation discarded at the start becomes a minimal model
after the additional sensor conflict. -/
example : ¬Minimal initial disputed ∧ Minimal (extend sensor) disputed ∧
    ¬Consequence (extend sensor) (atom switch) ∧ Consequence (extend battery) (atom switch) := by
  obtain ⟨h,⟨m,no⟩,_,yes⟩ := location_matters
  exact ⟨fun k => Bool.false_ne_true (h disputed k),m,no,yes⟩

/-- A one-glut cap would force the sensor clash, unlike minimization
by inclusion. There really is a one-glut model. -/
def AtMostOne (x : Fault → Evidence) :=
  ∀ a b, x a = .glut → x b = .glut → a = b

example :
    (∃ x, Models LP alternatives x ∧ AtMostOne x) ∧
    (∀ x, Models LP alternatives x → AtMostOne x → Holds x (clash sensor)) ∧
    ¬Consequence alternatives (clash sensor) := by
  refine ⟨⟨disputed,incomparable.1.model,?_⟩,?_,incomparable.2.2.2.2.1⟩
  · intro a b
    cases a <;> cases b <;> simp [disputed,Evidence.glut,Evidence.falseOnly]
  intro x m cap
  apply (holds_clash _).mpr
  exact (alternative_models.mp m).2.resolve_right
    (fun h => Fault.noConfusion (cap switch battery h.1 h.2))

end Tests.StudyMinimalLP
