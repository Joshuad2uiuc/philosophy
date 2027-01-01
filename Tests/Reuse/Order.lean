module

import Mathlib.Order.Directed
import Philosophy.Arguments.Euthyphro.Reconstruction
import Philosophy.Arguments.ParetianLiberal.Reconstruction
import Philosophy.Arguments.ProblemOfEvil.Reconstruction
import Philosophy.Arguments.Retention.Reconstruction
import Philosophy.Arguments.TestimonialInjustice.Reconstruction
import Philosophy.Arguments.ThirdMan.Reconstruction
import Philosophy.Arguments.Trolley.Reconstruction

/-! # Comparisons, their domains and the strength of their order conditions -/

namespace Reuse.Order
open Philosophy.Arguments

-- The Trolley defeat conditions jointly describe the same ordering as a
-- single voter's strict preference with ties permitted.
open Trolley.Reconstruction.Bystander in
example (r : Defeat) : Strict r ∧ NegativeTransitive r ↔
    ParetianLiberal.Reconstruction.Ordered (fun _ : Unit => r) :=
  ⟨fun h _ => h, fun h => h ()⟩

-- Non-identity concerns forms. The transitivity hypothesis ranges over all objects.
open ThirdMan.Reconstruction in
example {X : Type} (m : Theory X) (ni : NonIdentity m) (tr : Transitive m) :
    ParetianLiberal.Reconstruction.Strict
      (fun x y : Subtype m.form => m.partakes x.val y.val) :=
  ⟨fun x => ni x x.property, fun _ _ _ => tr _ _ _⟩

-- Explanation rules out a reversed pair but can still have a three-cycle.
private def cycle (x y : Fin 3) : Prop := y = x + 1

example : Euthyphro.Reconstruction.Strict (fun _ : Unit => cycle) ∧
    ¬ ParetianLiberal.Reconstruction.Strict cycle := by
  constructor
  · intro _ x y h
    have no : ∀ a b, cycle a b → ¬ cycle b a := by unfold cycle; decide
    exact no x y h
  · intro h
    exact (by decide : (2 : Fin 3) ≠ 0 + 1) (h.2 0 1 2 rfl rfl)

-- Order harms downwards. The equivalence below assumes an efficient selection
-- and the ability to avoid each harm separately.
open ProblemOfEvil.Reconstruction.Choice in
example {A E : Type} (c : Problem A E) (good : efficient c) (power : pointwise c) :
    joint c ↔ DirectedOn (flip (below c)) {p | c.feasible p} := by
  rw [joint_iff_directed c good power]
  exact ⟨fun h p hp q hq => h p q hp hq, fun h p q hp hq => h p hp q hq⟩

-- Recovering the ordered record requires distinct marks only among the ages
-- in range. The original theorem needs two distinguishable values.
open Retention.Reconstruction in
example {P A : Type} (a b : P) (diff : a ≠ b) (c : Channel A) (t : Nat) :
    Resolves P c t ↔ (∀ i ≤ t, c.keeps i) ∧ Set.InjOn c.mark {i | i ≤ t} := by
  rw [order_iff a b diff]
  exact and_congr_right fun _ =>
    ⟨fun h _ hi _ hj => h _ _ hi hj, fun h _ _ hi hj => h hi hj⟩

-- The credibility scale induces a strictly increasing family of sets of actions.
open TestimonialInjustice.Reconstruction in
example {A : Type} (q : Nat → A → Prop) :
    (∀ e, Withheld q e ↔ Deficit e ∧ LocalDrop e) ↔ StrictMono (fun i => {a | q i a}) := by
  rw [recognition_iff]
  constructor
  · rintro ⟨nested, sensitive⟩ i j lt
    have sub : {a | q i a} ⊆ {a | q j a} := fun a => nested i j lt.le a
    exact (Set.ssubset_iff_of_subset sub).mpr (sensitive i j lt)
  · intro h
    exact ⟨fun _ _ le _ ha => h.monotone le ha,
      fun _ _ lt => (Set.ssubset_iff_of_subset (h lt).le).mp (h lt)⟩

end Reuse.Order
