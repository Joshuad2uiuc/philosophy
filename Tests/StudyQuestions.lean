module

import Philosophy.Logic.Studies.Questions

namespace Tests.StudyQuestions
open Philosophy.Logic.Studies.Questions

open Issue Journey

example : entails (partition (fun j : Journey => j)) if_running := by
  intro state h x y hx hy
  exact congrArg stop_answer (h _ _ hx.1 hy.1)

example : ¬if_running.settles (fun j => j = stops ∨ j = passes) := by
  rw [running_train _ (by intro j; cases j <;> simp [runs])]
  intro h
  exact Bool.false_ne_true (h passes stops (.inr rfl) (.inl rfl))

example : if_running.settles (fun j => j = cancelled ∨ j = stops) := by
  apply if_running.stronger _ _ _ overlapping_answers.1
  intro j
  cases j <;> simp

open Discourse

example : ¬Discourse.seq (introduces false (· = (8 : Nat)))
    (check (fun g => g false = 8)) (fun _ => 0) (fun _ => 8) := by
  intro h
  have fixed := ((carry false (· = 8) (· = 8) (fun _ => 0) (fun _ => 8)).mp h).1
  exact (by decide : (0 : Nat) ≠ 8) (fixed true (by decide))

example (g : Bool → Nat) :
    succeeds (conditional (loans (fun r b : Nat => r = 2 ∧ b = 5))
      (receipts (fun r b => r + b = 7))) g := by
  rw [every_loan]
  rintro _ _ ⟨rfl, rfl⟩
  rfl

example : ¬succeeds (Discourse.seq (neg (neg select_red)) is_red) initial :=
  witness_lost.2

end Tests.StudyQuestions
