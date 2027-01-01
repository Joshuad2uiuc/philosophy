module

import Philosophy.Arguments.Halting.Reconstruction
import Philosophy.Arguments.Incompleteness.Reconstruction
import Philosophy.Arguments.Liar.Reconstruction
import Philosophy.Arguments.Ressentiment.Reconstruction
import Philosophy.Arguments.SelfMembership.Reconstruction
import Philosophy.Arguments.Undefinability.Reconstruction

/-!
# Which arguments end in a negated fixed point?

The last step is already available in Lean as `iff_not_self`. Use the local
self-membership proof to see exactly where each case reaches this step.
-/

namespace Reuse.Negation
open Philosophy.Arguments

private theorem impossible {p : Prop} (h : p ↔ ¬ p) : False :=
  SelfMembership.Reconstruction.contradiction h.mp h.mpr

-- The law must be correct for the very sentence obtained by diagonalizing
-- the negated test. Restricting correctness to an earlier language matters.
open Undefinability.Reconstruction in
example {n : Nat} (r : Library) (test : Form) (h : Legal n 1 test) : ¬ Correct r n test := by
  intro correct
  have negated : Legal n 1 (.neg test) := h
  exact impossible ((diagonal r empty negated).trans (not_congr (correct _ (well_formed negated))))

-- Halting provides a concrete witness to the failure of totality. The
-- argument uses determinism to compare two executions on the same input.
open Halting.Reconstruction in
example (c : Cmd) (h : Honest Halts c) :
    ¬ Stops c (query (code (diagonal c)) (code (diagonal c))) := by
  rintro ⟨t, ran⟩
  let i := code (diagonal c)
  have answer : t 0 ≠ 0 ↔ Halts (diagonal c) i := h _ _ _ ran
  have flips : Halts (diagonal c) i ↔ t 0 = 0 := by
    rw [diagonal_iff]
    exact ⟨fun ⟨_, other, z⟩ => deterministic ran other ▸ z, fun z => ⟨t, ran, z⟩⟩
  exact impossible (flips.symm.trans answer.symm)

-- Even without syntax or quotation, a function reversing a classification
-- cannot have a fixed point if the classification really divides the domain.
open Ressentiment.Reconstruction in
example {E T : Type} (g : History E T) (noble : T → Prop) (h : reversal g noble) :
    ∀ t, g.contrary t ≠ t := by
  intro t e
  have flip := ((reversal_iff g noble).mp h).2 t
  rw [e] at flip
  exact impossible flip

-- In the pointwise model of provability, the identity operator is crucial
-- to this particular contradiction. The constant true operator admits a solution.
open Incompleteness.Reconstruction.Tests in
example : (¬ ∃ d, (theory id).Fixed d (fun _ => False)) ∧
    (theory always).Fixed (fun _ => False) (fun _ => False) := by
  constructor
  · rintro ⟨d, h⟩
    exact impossible ((fixed_iff _ _ _).mp h false)
  · exact (fixed_iff _ _ _).mpr fun _ => ⟨False.elim, fun h => h trivial⟩

-- Object-language negation on pairs of supports has two distinct fixed points.
open Liar.Reconstruction in
example : inv glut = glut ∧ inv gap = gap ∧ glut ≠ gap := by
  refine ⟨rfl, rfl, fun e => ?_⟩
  exact (congrArg Value.yes e).mp trivial

end Reuse.Negation
