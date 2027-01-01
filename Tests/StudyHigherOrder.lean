module

import Philosophy.Logic.Studies.HigherOrder

open Philosophy.Logic.Studies.HigherOrder

/-- The full reading handles a two-edge path. -/
example : follows full (fun x y : Nat => y = x + 1) 3 5 :=
  (fullPaths _ _ _).mpr (.step (.step .start rfl) rfl)

/-- The missing inductive predicate in the restricted model cannot itself be admitted. -/
example : ¬ sparse (Path boat .dock) := by
  intro h
  have path := (recover sparse boat .dock .island h).mp island.2.1
  exact island.2.2 (propagate full boat _ _ path)

/-- Evaluation at zero alone refutes agreement. -/
example : ¬ agrees full (fun n : Nat => n = 0) (fun n => n = 1) := by
  intro h
  have ht := (pointTests _ _).mpr h
  exact Nat.zero_ne_one ((ht _ ⟨0, rfl⟩).mp rfl)
