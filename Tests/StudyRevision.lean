module

import Philosophy.Logic.Studies.Revision

open Philosophy.Logic.Studies.Revision

namespace RevisionTests

open Lamp

/-- With no prior preference, news about the fuse leaves the bulb open. -/
example (w : World) : revise (fun _ => 0) fuse w ↔ fuse w := by
  have possible : ∃ v, expand (prior (fun _ => 0)) fuse v :=
    ⟨(true, false), ⟨trivial, fun _ _ => Nat.le_refl _⟩, rfl⟩
  rw [compatible _ possible]
  exact ⟨fun h => h.2, fun h => ⟨⟨trivial, fun _ _ => Nat.le_refl _⟩, h⟩⟩

/-- Joint revision need not filter the previously best worlds when the
compatibility test fails. The cheaper fault here is the fuse. -/
example :
    (¬∃ w, expand (revise (cost 1 2) dark) (fun w => ¬fuse w) w) ∧
    ∃ w, revise (cost 1 2) (expand dark (fun w => ¬fuse w)) w := by
  constructor
  · rintro ⟨w, hw, intact⟩
    exact intact (competing_diagnoses.2.1 w hw)
  · exact consistent _ ⟨(false, true), .inr rfl, Bool.false_ne_true⟩

/-- The argument about relative cost applies beyond the displayed pair. -/
example : ¬Believes (revise (cost 6 5) dark) fuse :=
  fun h => (by decide : ¬6 < 5)
    ((fuse_iff_cheaper (f := 6) (b := 5) (by decide) (by decide)).2.mp h)

/-- An impossible input leaves no world. Its theory contains every claim. -/
example (r : Rank World) (p : Region World) :
    Believes (revise r (fun _ => False)) p := fun w h => (success r _ w h).elim

end RevisionTests
