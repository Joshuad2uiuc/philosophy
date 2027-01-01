module

import Philosophy.Arguments.Falsifiability.Reconstruction
import Philosophy.Arguments.ImitationGame.Reconstruction
import Philosophy.Arguments.Inquiry.Reconstruction
import Philosophy.Arguments.RuleFollowing.Reconstruction

/-! # Asking yes/no questions of a fixed respondent and a changing one -/

namespace Reuse.Questions
open Philosophy.Arguments Inquiry.Reconstruction ImitationGame.Reconstruction

variable {Q : Type}

private def plan : Falsifiability.Reconstruction.Plan Q → Plan Q Bool
  | .stop b => .give b
  | .ask q yes no => .ask q (plan yes) (plan no)

example (p : Falsifiability.Reconstruction.Plan Q) (read : Q → Bool) :
    Falsifiability.Reconstruction.run p read = run read (plan p) := by
  induction p with
  | stop => rfl
  | ask q _ _ ih jh =>
    cases h : read q <;> simp [Falsifiability.Reconstruction.run, plan, run, h, ih, jh]

-- A judge takes the negative branch first. A plan takes the positive branch first.
private def judge : Plan Q Bool → Judge Q
  | .give b => .guess b
  | .ask q yes no => .ask q (judge no) (judge yes)

private theorem empty (s : Step Unit Q) (j : Judge Q) : countX s j [] = 0 := by
  induction j with
  | guess b => cases b <;> rfl
  | ask _ _ _ ih jh => simp [countX, branch, ih, jh]

private def fixed (read : Q → Bool) : Step Unit Q := fun _ q => (read q, ())

-- On one unchanged respondent, guessing X contributes one vote.
example (read : Q → Bool) (p : Plan Q Bool) :
    countX (fixed read) (judge p) [()] = (run read p).toNat := by
  induction p with
  | give b => cases b <;> rfl
  | ask q yes no ih jh =>
    cases h : read q <;>
      simp [judge, countX, branch, run, fixed, h, empty] <;> assumption

-- No fixed answer makes the second reply differ from the first. A changing
-- respondent can give two different answers to one repeated question.
private def changed : Plan Unit Bool :=
  .ask () (.ask () (.give false) (.give true)) (.ask () (.give true) (.give false))

example : (∀ read, run read changed = false) ∧
    countX (fun b _ => (b, !b)) (judge changed) [true] = 1 := by
  refine ⟨fun read => ?_, rfl⟩
  cases h : read () <;> simp [changed, run, h]

section Arithmetic
open RuleFollowing.Reconstruction (Query Arithmetic Test reply)

-- A yes/no test of arithmetic replies can be embedded in the numeric protocol.
-- This direction forgets the transcript. A continuation using the whole reply
-- need not factor through the chosen yes/no test.
private def askNumbers (accept : Nat → Bool) : Plan Query Bool → Test
  | .give b => .finish b
  | .ask q yes no => .ask q (fun n => if accept n then askNumbers accept yes else askNumbers accept no)

example (a : Arithmetic) (accept : Nat → Bool) (p : Plan Query Bool) :
    (RuleFollowing.Reconstruction.run a (askNumbers accept p)).2 =
      run (fun q => accept (reply a q)) p := by
  induction p with
  | give => rfl
  | ask q _ _ ih jh =>
    cases h : accept (reply a q) <;>
      simp [askNumbers, RuleFollowing.Reconstruction.run, run, h, ih, jh]

end Arithmetic

end Reuse.Questions
