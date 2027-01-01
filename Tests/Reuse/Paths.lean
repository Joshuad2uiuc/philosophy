module

import Philosophy.Connections.Paths

/-!
# What counts as a path?

These two-way translations use the existing Mathlib closures. Each proof quantifies
over the original relation or model. A relation of causes, an information channel
and a relation of memory can share the induction rule while disagreeing on edges.
-/

namespace Reuse.Paths
open Philosophy.Arguments Relation

variable {X : Type} (r : X → X → Prop) (x y : X)

-- Zero or more directed steps.

example : Apperception.Revision.Includes r x y ↔ ReflTransGen r x y :=
  Apperception.Revision.Includes.iff_refl_trans_gen

example : ChildAtTheWell.Reconstruction.Reached r x y ↔ ReflTransGen r x y :=
  ChildAtTheWell.Reconstruction.Reached.iff_refl_trans_gen

example : Conceivability.Comparison.Reach r x y ↔ ReflTransGen r x y :=
  Conceivability.Comparison.Reach.iff_refl_trans_gen

example : Luminosity.Reconstruction.Path r x y ↔ ReflTransGen r x y :=
  Luminosity.Reconstruction.Path.iff_refl_trans_gen

example : Naming.Reconstruction.Path r x y ↔ ReflTransGen r x y :=
  Naming.Reconstruction.Path.iff_refl_trans_gen

example : Ontological.ScottKB.Frames.Reach r x y ↔ ReflTransGen r x y :=
  Ontological.ScottKB.Frames.Reach.iff_refl_trans_gen

example : RealDistinction.Reconstruction.Reaches r x y ↔ ReflTransGen r x y :=
  RealDistinction.Reconstruction.Reaches.iff_refl_trans_gen

example : SkepticalTrilemma.Reconstruction.Reach r x y ↔ ReflTransGen r x y :=
  SkepticalTrilemma.Reconstruction.Reach.iff_refl_trans_gen

-- These two grow a path at its first edge.

example : ChineseRoom.Reconstruction.Path r x y ↔ ReflTransGen r x y :=
  ChineseRoom.Reconstruction.Path.iff_refl_trans_gen

example : SecondWay.Reconstruction.Route r x y ↔ ReflTransGen r x y :=
  SecondWay.Reconstruction.Route.iff_refl_trans_gen

-- At least one directed edge.

example : Chariot.Exchange.Chain r x y ↔ TransGen r x y :=
  Chariot.Exchange.Chain.iff_trans_gen

example : Fission.Revision.Path r x y ↔ TransGen r x y :=
  Fission.Revision.Path.iff_trans_gen

example {E : Type*} (s : E → E → Prop) (a b : E) :
    Preemption.Reconstruction.Chain s a b ↔ TransGen s a b :=
  Preemption.Reconstruction.Chain.iff_trans_gen

open Fission.Reconstruction in
example (g : Life X) : Continuous g x y ↔ TransGen (Direct g) x y :=
  Fission.Reconstruction.Continuous.iff_trans_gen

-- Equivalence closure permits reversing an edge.

example : Analyticity.Reconstruction.Path r x y ↔ EqvGen r x y :=
  Analyticity.Reconstruction.Path.iff_eqv_gen

example : Apperception.Reconstruction.Path r x y ↔ EqvGen r x y :=
  Apperception.Reconstruction.Path.iff_eqv_gen

example : InformativeIdentity.Exchange.Path r x y ↔ EqvGen r x y :=
  InformativeIdentity.Exchange.Path.iff_eqv_gen

open MemoryIdentity.Reconstruction in
example (h : History X) : Linked h x y ↔ EqvGen h.recalls x y :=
  MemoryIdentity.Reconstruction.Linked.iff_eqv_gen

-- Conceivability.Linked uses a derived edge. Two worlds share a predecessor.
example : Conceivability.Comparison.Linked r x y ↔
    ReflTransGen (fun b c => ∃ a, r a b ∧ r a c) x y :=
  Conceivability.Comparison.Linked.iff_shared_predecessors

-- An arbitrary path in the regress development forgets its exact length.
open IntellectualistRegress.Reconstruction in
example {P : Type} (s : Practice X P) :
    (∃ n, s.Chain n x y) ↔ ReflTransGen s.Guide x y :=
  IntellectualistRegress.Reconstruction.Practice.exists_chain_iff s

-- Reaching a basic level at some finite depth. Forgetting the bound cannot
-- establish that a specific explanatory budget suffices.
open UnrealityOfTime.Reconstruction in
example {T : Type} (a : Account X T) :
    (∃ n, reaches a n x) ↔ ∃ y, ReflTransGen (transfer a) x y ∧ a.basic y :=
  UnrealityOfTime.Reconstruction.exists_depth_iff a

-- Pointwise grounding is the induction principle for predecessors.
example : SecondWay.Reconstruction.Grounded r x ↔ Acc r x :=
  SecondWay.Reconstruction.local_grounding

-- Assertion needs a starting judgment and a separate rule for changing mode.
-- Only the within-mode comparisons form the path here.
open Assertion.Reconstruction in
example (linked : Bool) (basis : Basis) (m : Mode) (q : Job) (b : Bool) :
    Reach linked basis m q b ↔ ∃ s p, basis s p b ∧
      ReflTransGen (fun x y => comparison x y b) p q ∧ (s = m ∨ linked = true) :=
  Assertion.Reconstruction.Reach.iff_comparison_path linked basis m q b

-- The temporal restriction survives taking finite paths.
open Death.Reconstruction in
example (link : Link) : Forward link ↔ Forward (ReflTransGen link) :=
  Death.Reconstruction.forward_iff_paths link

-- Silently closing a tolerance under nonempty paths would change the
-- judgment at every threshold strictly between zero and the size of the ship.
open ShipOfTheseus.Reconstruction in
example (n q : Nat) :
    (∀ s t : Stage n, TransGen (tolerates q) s t → tolerates q s t) ↔ q = 0 ∨ n ≤ q :=
  ShipOfTheseus.Reconstruction.closed_iff_threshold n q

-- The boundary cases distinguish the three closures.
example : ReflTransGen (fun _ _ : Unit => False) () () ∧
    ¬ TransGen (fun _ _ : Unit => False) () () := by
  refine ⟨.refl, ?_⟩
  intro h
  cases h with
  | single e | tail _ e => exact e

private def arrow (a b : Bool) := a = false ∧ b = true

example : EqvGen arrow true false ∧ ¬ ReflTransGen arrow true false := by
  have stays (y : Bool) (h : ReflTransGen arrow true y) : y = true := by
    induction h with
    | refl => rfl
    | tail _ e _ => exact e.2
  exact ⟨.symm _ _ (.rel _ _ ⟨rfl, rfl⟩), fun h => Bool.false_ne_true (stays false h)⟩

-- A two-plank ship can tolerate both individual repairs but reject their
-- endpoints. Direct transitivity and closure fail at the same threshold.
open ShipOfTheseus.Reconstruction in
example :
    TransGen (tolerates 1) (first 2) (last 2) ∧ ¬ tolerates 1 (first 2) (last 2) ∧
    ¬ (∀ s t u : Stage 2, tolerates 1 s t → tolerates 1 t u → tolerates 1 s u) := by
  let middle : Stage 2 := .afloat ⟨1, by decide⟩
  have left : tolerates 1 (first 2) middle := by simp [difference, first, middle, changes]
  have right : tolerates 1 middle (last 2) := by simp [difference, middle, last, changes]
  refine ⟨.tail (.single left) right, ?_, ?_⟩
  · simp [difference, first, last, changes]
  · rw [transitive_iff]
    decide

-- A zero-step path gives no evidence of a one-step guide.
open IntellectualistRegress.Reconstruction in
example {P : Type} (s : Practice X P) (strict : ∀ a, ¬ s.before a a) :
    ReflTransGen s.Guide x x ∧ ¬ s.Chain 1 x x := by
  refine ⟨.refl, ?_⟩
  intro path
  cases path with
  | step link rest =>
    cases rest
    exact strict x (s.earlier link)

-- A single transfer reaches a basic level. The budget of zero still fails.
open UnrealityOfTime.Reconstruction in
example : ∃ a : Account Bool Unit, (∃ n, reaches a n false) ∧ ¬ reaches a 0 false := by
  let a : Account Bool Unit := ⟨fun _ _ _ => .present, arrow, (· = true)⟩
  have edge : transfer a false true := ⟨⟨rfl, rfl⟩, fun _ _ => .present, fun _ _ => rfl⟩
  exact ⟨a, (exists_depth_iff a).mpr ⟨true, .single edge, rfl⟩, Bool.false_ne_true⟩

-- One outgoing edge does not supply a predecessor common to both endpoints.
open Conceivability.Comparison in
example : Reach arrow false true ∧ ¬ Linked arrow false true := by
  refine ⟨.more .root ⟨rfl, rfl⟩, fun h => ?_⟩
  have path := Linked.iff_shared_predecessors.mp h
  have impossible : true = false := Philosophy.Logic.Paths.forward (p := (· = false)) path
    (fun _ _ ⟨_, a, _⟩ eq => False.elim (Bool.false_ne_true (eq.symm.trans a.2))) rfl
  exact Bool.false_ne_true impossible.symm

-- Changing modes needs the independent link even with a seed for this very job.
open Assertion.Reconstruction in
example (q : Job) (b : Bool) :
    let seed : Basis := fun m _ _ => m = .handle
    Reach true seed .assertFit q b ∧ ¬ Reach false seed .assertFit q b := by
  intro seed
  refine ⟨.articulate rfl (.start rfl), fun h => ?_⟩
  obtain ⟨m, _, hm, _, switch⟩ := (Reach.iff_comparison_path _ _ _ _ _).mp h
  have eq : m = .handle := hm
  cases eq
  simp at switch

-- With a common edge relation, concatenate a path built from its last
-- edge with one built from its first. No identification of their meanings
-- follows for studies that choose different relations.
example {z : X} (a : Naming.Reconstruction.Path r x y)
    (b : SecondWay.Reconstruction.Route r y z) : ChineseRoom.Reconstruction.Path r x z :=
  ChineseRoom.Reconstruction.Path.iff_refl_trans_gen.mpr
    ((Naming.Reconstruction.Path.iff_refl_trans_gen.mp a).trans
      (SecondWay.Reconstruction.Route.iff_refl_trans_gen.mp b))

-- Nonempty paths can be used where a zero-length path is also allowed.
example (c : Chariot.Exchange.Chain r x y) : Luminosity.Reconstruction.Path r x y :=
  Luminosity.Reconstruction.Path.iff_refl_trans_gen.mpr
    (Chariot.Exchange.Chain.iff_trans_gen.mp c).to_reflTransGen

-- Reversal genuinely adds paths, even between the original study types.
example : Analyticity.Reconstruction.Path arrow true false ∧
    ¬ Naming.Reconstruction.Path arrow true false := by
  refine ⟨.turn (.step ⟨rfl, rfl⟩), fun p => ?_⟩
  have stay := Naming.Reconstruction.Path.iff_refl_trans_gen.mp p
  exact Bool.false_ne_true
    (Philosophy.Logic.Paths.forward (p := (· = true)) stay (fun _ _ e _ => e.2) rfl)

end Reuse.Paths
