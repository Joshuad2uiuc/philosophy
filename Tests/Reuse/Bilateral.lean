module

import Philosophy.Arguments.Noncontradiction.Reconstruction
import Philosophy.Connections.Liar

/-! # A common evaluation for the shared fragment of two four-valued languages -/

namespace Reuse.Bilateral
open Philosophy.Arguments.Noncontradiction.Reconstruction
open Philosophy.Logic Philosophy.Connections

variable {A : Type}

private def evidence (x : Value) : Bilateral.Evidence := ⟨x.yes, x.no⟩

private def translate : Formula A → Bilateral.Formula A
  | .atom a => .atom a
  | .deny p => .neg (translate p)
  | .joint p q => .conj (translate p) (translate q)

private theorem preserved (v : A → Value) (p : Formula A) :
    evidence (eval v p) = Bilateral.eval (fun a => evidence (v a)) (translate p) := by
  induction p with
  | atom => rfl
  | deny _ ih => exact congrArg Bilateral.Evidence.neg ih
  | joint _ _ ih jh => exact congr (congrArg Bilateral.Evidence.conj ih) jh

-- Compose with the existing Liar bridge. Passing from two bits to two
-- propositions requires no new assumptions about truth or reference.
example (v : A → Value) (p : Formula A) :
    ¬ Glut (eval v p) ↔ Philosophy.Arguments.Liar.Reconstruction.Consistent
      (Liar.value (Bilateral.eval (fun a => evidence (v a)) (translate p))) := by
  rw [← preserved]
  exact Iff.rfl

-- Answering every atom and avoiding contradictory answers are independent.
example : Answered both ∧ ¬ (evidence both).Consistent :=
  ⟨Or.inl rfl, fun h => h ⟨rfl, rfl⟩⟩

example : (evidence neither).Consistent ∧ ¬ Answered neither := by
  simp [Bilateral.Evidence.Consistent, evidence, Answered, neither]

end Reuse.Bilateral
