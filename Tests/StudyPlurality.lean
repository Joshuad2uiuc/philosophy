module

import Philosophy.Logic.Studies.Plurality

namespace PluralityTests
open Philosophy.Logic.Studies.Plurality

/-- Two critics alternate admiration. Each reaches both, neither admires itself. -/
example : Critics.SomePlural (Critics.Closed (fun _ : Bool => True) (fun x y => y = !x)) := by
  apply (Critics.closed_iff_reachable ..).mpr
  exact ⟨false, fun y _ => ⟨trivial, by cases y <;> decide⟩⟩

example : ¬Critics.SomePlural (Critics.Closed (fun _ : Bool => False) (fun _ _ => False)) := by
  intro h
  obtain ⟨x, safe⟩ := (Critics.closed_iff_reachable ..).mp h
  exact (safe x .start).1

open Determiner

def vote : Roster Nat := ⟨[0, 1, 2], by decide⟩
def yes (i : Nat) := decide (i < 2)

example : most vote (fun _ => true) (fun _ => true) :=
  most_right_increasing (B := yes) vote (fun _ _ => rfl) (by unfold most; decide)

example : ¬Intersective (most vote) := by
  intro h
  have symm := (symmetry_iff_intersection (most_conservative vote)).mpr h
  have lost : ¬most vote yes (fun i => i == 0) := by unfold most; decide
  exact lost ((symm (fun i => i == 0) yes).mp (by unfold most; decide))

end PluralityTests
