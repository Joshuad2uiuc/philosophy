module

import Philosophy.Logic.Studies.Variation

namespace Tests.StudyVariation
open Philosophy.Logic.Studies.Variation

/-- Equality is a transitive relation that actually supplies a path. -/
example : deducible (Order.fixed Eq) Order.links Order.shortcut :=
  (Order.fixed_iff _).mpr ⟨⟨5, 5, 5, rfl, rfl⟩, fun _ _ _ => Eq.trans⟩

/-- The empty relation is transitive without supplying the path. -/
example : ¬deducible (Order.fixed (fun _ _ => False)) Order.links Order.shortcut := by
  intro d
  obtain ⟨_, _, _, bad, _⟩ := ((Order.fixed_iff _).mp d).1
  exact bad

example : ¬deducible (Order.endpoints 8 9) Order.links Order.shortcut :=
  fun d => Nat.lt_irrefl 9 ((Order.room ..).mp d)

example : deducible (Order.endpoints 8 10) Order.links Order.shortcut :=
  (Order.room ..).mpr (by decide)

open Cut

/-- No extra premise is needed to chain a second ordinary deduction. -/
example : deducible anyNumber [lower] [fun x => x ≠ 0] := by
  apply chain first
  rw [deducible_iff]
  refine ⟨⟨1, trivial, by simp [verifies, positive]⟩, ?_⟩
  intro x _ h
  simp [verifies, positive] at h
  simp [verifies]
  omega

/-- The bound four restores compatibility but the inference now has
a counterexample in its second step. -/
example : compatible anyNumber [lower, below 4] ∧
    ¬deducible anyNumber [positive, below 4] [small] := by
  refine ⟨⟨3, trivial, by simp [verifies, lower, below]⟩, ?_⟩
  intro d
  have bad := d.2 3 trivial (by simp [verifies, positive, below])
  simp [verifies, small] at bad

end Tests.StudyVariation
