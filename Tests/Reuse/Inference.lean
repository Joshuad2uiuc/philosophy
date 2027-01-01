module

import Mathlib.Order.Filter.AtTopBot.Basic
import Philosophy.Arguments.Achilles.Reconstruction
import Philosophy.Arguments.ConsequenceArgument.Reconstruction
import Philosophy.Arguments.ExternalWorld.Reconstruction
import Philosophy.Arguments.Grue.Reconstruction
import Philosophy.Arguments.Implicature.Reconstruction
import Philosophy.Arguments.Incompatibility.Reconstruction
import Philosophy.Arguments.Induction.Comparison
import Philosophy.Arguments.Lottery.Reconstruction
import Philosophy.Arguments.Luminosity.Reconstruction
import Philosophy.Arguments.OpenQuestion.Readings
import Philosophy.Arguments.Sorites.Readings
import Philosophy.Arguments.TheGiven.Reconstruction

/-! # Inferential patterns with different philosophical interpretations -/

namespace Reuse.Inference
open Philosophy.Arguments

section Support

-- A context inclusion is pointwise entailment. The external world study
-- additionally requires the evidence to hold at the actual point.
example {W : Type} (e p : W → Prop) (w : W) :
    ExternalWorld.Reconstruction.know w e p ↔ e w ∧ Implicature.Reconstruction.K e p :=
  Iff.rfl

example {W : Type} (e p : W → Prop) :
    Implicature.Reconstruction.Entails e p ↔ Incompatibility.Reconstruction.sub e p := Iff.rfl

example : Implicature.Reconstruction.K (fun _ : Unit => False) (fun _ => False) ∧
    ¬ ExternalWorld.Reconstruction.know () (fun _ => False) (fun _ => False) :=
  ⟨fun _ h => h, fun h => h.1⟩

-- Compatibility always includes the actual case in The Given. The extra
-- local premise of the external world definition is then discharged.
open TheGiven.Reconstruction in
example (stable : Prop) (r : Record) (p : Setup → Prop) :
    settles stable r p ↔ ExternalWorld.Reconstruction.know actual (compatible stable r) p :=
  ⟨fun h => ⟨real_case stable r, h⟩, fun h => h.2⟩

end Support

section Closure
open ConsequenceArgument.Reconstruction Lottery.Reconstruction

-- Closure under nonempty finite consequence supplies Beta. To obtain Alpha
-- as well one must accept the always-true claim.
example {W : Type} (n : Operator W) :
    Alpha n ∧ Beta n ↔ n yes ∧ consequences n := by
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a _ (fun _ => trivial),
      (deduction_iff n).mpr ⟨agglomerate_from_rules a b, closure_from_rules a b⟩⟩
  · rintro ⟨top, h⟩
    obtain ⟨join, weak⟩ := (deduction_iff n).mp h
    exact ⟨fun p all => weak yes p top (fun w _ => all w),
      beta_from_closure_and_agglomeration weak join⟩

example : consequences (fun _ : Event Unit => False) ∧ ¬ Alpha (fun _ : Region Unit => False) :=
  ⟨(deduction_iff _).mpr ⟨fun _ _ h _ => h, fun _ _ h _ => h⟩,
    fun h => h yes (fun _ => trivial)⟩

end Closure

section Margins
open Luminosity.Reconstruction

-- The stronger conclusion also rules out K at the witness. Forget that conjunct
-- to recover Sorites.Exchange.cold_step with exactly the same endpoint assumptions.
example {n : Nat} {C A K : Nat → Prop} (start : C 0) (last : ¬ C n)
    (attention : ∀ i, i < n → A i → K i) (safe : Sorites.Exchange.Margin n C K) :
    ∃ i, i < n ∧ C i ∧ ¬ C (i+1) ∧ ¬ A i := by
  obtain ⟨i, lt, now, later, _, unavailable⟩ :=
    countercase (C := C) (P := A) (K := K) (n := n) ⟨start, last⟩ attention safe
  exact ⟨i, lt, now, later, unavailable⟩

-- With only endpoints and attention, A can still hold everywhere.
example : ends 1 (· = 0) ∧ attends 1 (fun _ => True) (fun _ => True) ∧
    ¬ Sorites.Exchange.Margin 1 (· = 0) (fun _ => True) :=
  ⟨⟨rfl, by decide⟩, fun _ _ h => h, fun h => Nat.noConfusion (h 0 (by decide) trivial)⟩

end Margins

section Stability
open Induction.Comparison OpenQuestion.Boundary

-- A depth-tag expression implies eventual success for the last-observation
-- predictor. Neither study promises it gets the next answer right immediately.
example (g : Nat → Bool) (h : ∃ q, OpenQuestion.Reconstruction.Expresses allDepths tag g q) :
    eventually last g :=
  limit_last g ((tag_boundary g).mp h)

example : ¬ Settles alternate :=
  fun h => alternating ((tag_boundary alternate).mpr h)

-- The three tail conditions share a quantifier over natural numbers. They
-- differ in the test that must hold and which parameters may change the bound.
open Filter

example (m : Method) (w : Nat → Bool) :
    eventually m w ↔ ∀ᶠ k in atTop, right m w k := eventually_atTop.symm

open Grue.Reconstruction in
example (r : Rule) (p : Stream → Prop) :
    Learns r p ↔ ∀ s, p s → ∀ᶠ k in atTop, r k s = s := by
  simp only [Learns, eventually_atTop]

open Achilles.Reconstruction in
example (s : Nat → Rat) (l : Rat) :
    Approaches s l ↔ ∀ ε : Rat, 0 < ε → ∀ᶠ n in atTop, l - ε < s n ∧ s n < l + ε := by
  simp only [Approaches, eventually_atTop]

-- Eventual correctness on settling streams leaves room for earlier mistakes.
example : meets last ∧ ¬ neverMiss last := ⟨limit_last, impossible last⟩

end Stability
end Reuse.Inference
