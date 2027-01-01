module

import Philosophy.Arguments.Chamberlain.Reconstruction
import Philosophy.Arguments.Maximin.Reconstruction
import Philosophy.Arguments.MereAddition.Reconstruction
import Philosophy.Arguments.SurplusValue.Reconstruction
import Philosophy.Arguments.Utility.Reconstruction

/-! # Use the library sum for ledgers, holdings, draws and populations -/

namespace Reuse.Totals
open Philosophy.Arguments

private theorem holdings (xs : List Nat) : Chamberlain.Reconstruction.total xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Chamberlain.Reconstruction.total, List.sum_cons, ih]

example {X R : Type} [Lean.Grind.Field R] (f : X → R) (xs : List X) :
    SurplusValue.Reconstruction.total f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [SurplusValue.Reconstruction.total, List.map_cons, List.sum_cons, ih]

open Maximin.Reconstruction

private theorem draws {X : Type} (u : X → Nat) (xs : List X) :
    sum u xs = (xs.map u).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum, List.map_cons, List.sum_cons, ih]

example {X : Type} (xs : List X) (ne : xs ≠ []) (u v : Plan X) :
    Robust (fixed xs) u v ↔ (xs.map v).sum ≤ (xs.map u).sum := by
  rw [fixed_prior xs ne, draws, draws]

-- Repetition changes a lottery even if the set of possible positions stays fixed.
example : Robust (fixed [true, false]) Bool.toNat (fun b => (!b).toNat) ∧
    ¬ Robust (fixed [true, false, false]) Bool.toNat (fun b => (!b).toNat) := by
  rw [fixed_prior _ (by decide), fixed_prior [true, false, false] (by decide)]
  decide

open MereAddition.Reconstruction

private def population : Pop → List Nat
  | .uniform n q => List.replicate n q
  | .split n x y => List.replicate n x ++ List.replicate n y

example (p : Pop) : total p = (population p).sum := by
  cases p <;> simp [population, total, List.sum_append]

-- An equal sum says nothing about equal means when the sizes differ.
example : total (.uniform 1 2) = total (.uniform 2 1) ∧
    twiceMean (.uniform 1 2) ≠ twiceMean (.uniform 2 1) := by decide

-- The utility theorem requires equal lengths. The arithmetic identity across
-- different population sizes above carries no such preference judgment.
open Utility.Reconstruction in
example (f : Score) (gain : Gain f) (transfer : Transfer f) (xs ys : List Nat)
    (eq : xs.length = ys.length) :
    f xs ≤ f ys ↔ Chamberlain.Reconstruction.total xs ≤ Chamberlain.Reconstruction.total ys := by
  rw [holdings, holdings]
  exact (total_iff f).mpr ⟨gain, transfer⟩ xs ys eq

end Reuse.Totals
