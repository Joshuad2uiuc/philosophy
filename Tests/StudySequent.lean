module

import Philosophy.Logic.Studies.Sequent

namespace StudySequentTests

open Philosophy.Logic.Studies.Sequent Formula

/-- Use p ∧ q as a lemma and then discharge it. -/
theorem detour : Derives .multiple true [atom 0, atom 1] [atom 1] := by
  have build : Derives .multiple true [atom 0, atom 1] [conj (atom 0) (atom 1)] :=
    .conjRight (.init (i := 0) (Or.inl rfl) (by simp) (by simp))
      (.init (i := 1) (Or.inl rfl) (by simp) (by simp))
  have take : Derives .multiple true [conj (atom 0) (atom 1)] [atom 1] :=
    .conjLeft (.init (i := 1) (Or.inl rfl) (by simp) (by simp))
  exact .cut (Γ := [atom 0, atom 1]) (Ξ := []) (Δ := []) rfl build take

example : Derives .multiple false [atom 0, atom 1] [atom 1] :=
  eliminate_cut detour

/-- The conclusion can be permuted and widened. -/
example : Derives .multiple false [atom 1, atom 0] [atom 2, atom 1] :=
  structural (eliminate_cut detour) (by intro p; simp [or_comm]) (by simp)

example : ¬Derives .single true [] [neg (atom 4), atom 4] := by
  intro h
  have tooMany := width h
  simp [Fits] at tooMany

example : ¬Derives .single true [neg (neg (atom 4))] [atom 4] :=
  (double_negation 4).2.2

example : ¬Derives .multiple true [] [] :=
  fun h => sound h (fun _ => false) true (fun _ => rfl) (by simp [Side]) (by simp [Side])

end StudySequentTests
