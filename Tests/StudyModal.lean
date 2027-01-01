module

import Philosophy.Logic.Studies.Modal

namespace StudyModalTests
open Philosophy.Logic.Studies.Modal

example : dia cycle (· = true) false ∧ ¬Reflexive cycle :=
  ⟨switch_frame.1 _ _ switch_frame.2.1,
   fun h => switch_frame.2.2 ((t_iff cycle).mpr h)⟩

example : ∀ p x, dia (W := Bool) Eq p x → box Eq (dia Eq p) x :=
  ((s5_iff (W := Bool) Eq).mpr
    ⟨fun _ => rfl, fun _ _ e => e.symm, fun _ _ _ e f => e.trans f⟩).2

/-- The remote name can be reached, but the box there holds vacuously. -/
example (r : Frame Bool) (hr : ∀ x y, r x y ↔ x = false ∧ y = true) :
    jump false (dia r (nominal true)) true ∧
    jump true (box r (fun _ => False)) true ∧
    ¬jump false (dia r (fun _ => False)) true := by
  refine ⟨⟨true, (hr _ _).mpr ⟨rfl, rfl⟩, rfl⟩, ?_, ?_⟩
  · intro y e
    exact Bool.false_ne_true ((hr _ _).mp e).1.symm
  · rintro ⟨_, _, h⟩
    exact h

example (a : Basic) (h : frameValid cycle a) : frameValid loop a :=
  hybrid_separation.1 a h

/-- Reach the opposite corner after reversing the order of the moves. -/
example : dia (vertical cycle) (dia (horizontal street) (· = (true, true))) (false, false) :=
  ((product_laws street cycle).1 (· = (true, true)) (false, false)).mp
    ⟨(true, false), ⟨Or.inl rfl, rfl⟩, (true, true), ⟨rfl, rfl⟩, rfl⟩

end StudyModalTests
