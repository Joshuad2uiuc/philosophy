module

public import Philosophy.Arguments.Analyticity.Reconstruction
public import Philosophy.Arguments.Apperception
public import Philosophy.Arguments.Assertion.Reconstruction
public import Philosophy.Arguments.Chariot.Readings
public import Philosophy.Arguments.ChildAtTheWell.Reconstruction
public import Philosophy.Arguments.ChineseRoom.Reconstruction
public import Philosophy.Arguments.Conceivability.Comparison
public import Philosophy.Arguments.Death.Reconstruction
public import Philosophy.Arguments.Fission
public import Philosophy.Arguments.InformativeIdentity.Readings
public import Philosophy.Arguments.IntellectualistRegress.Reconstruction
public import Philosophy.Arguments.Luminosity.Reconstruction
public import Philosophy.Arguments.MemoryIdentity.Reconstruction
public import Philosophy.Arguments.Naming.Reconstruction
public import Philosophy.Arguments.Ontological.ScottKB
public import Philosophy.Arguments.Preemption.Reconstruction
public import Philosophy.Arguments.RealDistinction.Reconstruction
public import Philosophy.Arguments.SecondWay.Reconstruction
public import Philosophy.Arguments.ShipOfTheseus.Reconstruction
public import Philosophy.Arguments.SkepticalTrilemma.Reconstruction
public import Philosophy.Arguments.UnrealityOfTime.Reconstruction
public import Philosophy.Logic.Paths

/-!
# Which paths can share a proof?

Import this module to use the translations by name. Each study can also
use the generic rules of `Logic.Paths` in its own proofs without re-exporting
Mathlib or importing another study. The local inductive types and their
induction principles remain available.
-/

public section
namespace Philosophy.Arguments
open Relation

variable {X : Type} {r : X → X → Prop} {x y : X}

/-! ## Zero or more directed steps -/

theorem Apperception.Revision.Includes.iff_refl_trans_gen :
    Apperception.Revision.Includes r x y ↔ ReflTransGen r x y :=
  Logic.Paths.directed Apperception.Revision.Includes.rec

theorem ChildAtTheWell.Reconstruction.Reached.iff_refl_trans_gen :
    ChildAtTheWell.Reconstruction.Reached r x y ↔ ReflTransGen r x y :=
  Logic.Paths.directed ChildAtTheWell.Reconstruction.Reached.rec

theorem Conceivability.Comparison.Reach.iff_refl_trans_gen :
    Conceivability.Comparison.Reach r x y ↔ ReflTransGen r x y :=
  Logic.Paths.directed Conceivability.Comparison.Reach.rec

theorem Luminosity.Reconstruction.Path.iff_refl_trans_gen :
    Luminosity.Reconstruction.Path r x y ↔ ReflTransGen r x y :=
  Logic.Paths.directed Luminosity.Reconstruction.Path.rec

theorem Naming.Reconstruction.Path.iff_refl_trans_gen :
    Naming.Reconstruction.Path r x y ↔ ReflTransGen r x y :=
  Logic.Paths.directed Naming.Reconstruction.Path.rec

theorem Ontological.ScottKB.Frames.Reach.iff_refl_trans_gen :
    Ontological.ScottKB.Frames.Reach r x y ↔ ReflTransGen r x y :=
  Logic.Paths.directed Ontological.ScottKB.Frames.Reach.rec

theorem RealDistinction.Reconstruction.Reaches.iff_refl_trans_gen :
    RealDistinction.Reconstruction.Reaches r x y ↔ ReflTransGen r x y :=
  Logic.Paths.directed RealDistinction.Reconstruction.Reaches.rec

theorem SkepticalTrilemma.Reconstruction.Reach.iff_refl_trans_gen :
    SkepticalTrilemma.Reconstruction.Reach r x y ↔ ReflTransGen r x y :=
  Logic.Paths.directed SkepticalTrilemma.Reconstruction.Reach.rec

-- The next two induction principles expose the first edge.

theorem ChineseRoom.Reconstruction.Path.iff_refl_trans_gen :
    ChineseRoom.Reconstruction.Path r x y ↔ ReflTransGen r x y :=
  Logic.Paths.from_head ChineseRoom.Reconstruction.Path.rec

theorem SecondWay.Reconstruction.Route.iff_refl_trans_gen :
    SecondWay.Reconstruction.Route r x y ↔ ReflTransGen r x y :=
  Logic.Paths.from_head SecondWay.Reconstruction.Route.rec

/-! ## One or more directed steps -/

theorem Chariot.Exchange.Chain.iff_trans_gen :
    Chariot.Exchange.Chain r x y ↔ TransGen r x y :=
  Logic.Paths.nonempty Chariot.Exchange.Chain.rec

theorem Fission.Revision.Path.iff_trans_gen :
    Fission.Revision.Path r x y ↔ TransGen r x y :=
  Logic.Paths.nonempty Fission.Revision.Path.rec

theorem Preemption.Reconstruction.Chain.iff_trans_gen
    {E : Type*} {s : E → E → Prop} {a b : E} :
    Preemption.Reconstruction.Chain s a b ↔ TransGen s a b :=
  Logic.Paths.nonempty Preemption.Reconstruction.Chain.rec

theorem Fission.Reconstruction.Continuous.iff_trans_gen {g : Fission.Reconstruction.Life X} :
    Fission.Reconstruction.Continuous g x y ↔ TransGen (Fission.Reconstruction.Direct g) x y :=
  Logic.Paths.nonempty Fission.Reconstruction.Continuous.rec

/-! ## Reversal allowed -/

theorem Analyticity.Reconstruction.Path.iff_eqv_gen :
    Analyticity.Reconstruction.Path r x y ↔ EqvGen r x y :=
  Logic.Paths.reversible Analyticity.Reconstruction.Path.rec

theorem Apperception.Reconstruction.Path.iff_eqv_gen :
    Apperception.Reconstruction.Path r x y ↔ EqvGen r x y :=
  Logic.Paths.reversible Apperception.Reconstruction.Path.rec

theorem InformativeIdentity.Exchange.Path.iff_eqv_gen :
    InformativeIdentity.Exchange.Path r x y ↔ EqvGen r x y :=
  Logic.Paths.reversible InformativeIdentity.Exchange.Path.rec

theorem MemoryIdentity.Reconstruction.Linked.iff_eqv_gen
    {h : MemoryIdentity.Reconstruction.History X} :
    MemoryIdentity.Reconstruction.Linked h x y ↔ EqvGen h.recalls x y :=
  Logic.Paths.reversible MemoryIdentity.Reconstruction.Linked.rec

/-! ## Edges and restrictions specific to a study -/

-- Conceivability.Linked uses a derived edge. Two worlds share a predecessor.
theorem Conceivability.Comparison.Linked.iff_shared_predecessors :
    Conceivability.Comparison.Linked r x y ↔ ReflTransGen (fun b c => ∃ a, r a b ∧ r a c) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | step _ e f ih => exact .tail ih ⟨_, e, f⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨a, u, v⟩ := e
      exact .step ih u v

-- An arbitrary path in the regress development forgets its exact length.
open IntellectualistRegress.Reconstruction in
theorem IntellectualistRegress.Reconstruction.Practice.exists_chain_iff
    {P : Type} (s : Practice X P) :
    (∃ n, s.Chain n x y) ↔ ReflTransGen s.Guide x y := by
  constructor
  · rintro ⟨_, h⟩
    induction h with
    | base => exact .refl
    | step e _ ih => exact .tail ih e
  · intro h
    induction h with
    | refl => exact ⟨0, .base _⟩
    | tail _ e ih =>
      obtain ⟨n, chain⟩ := ih
      exact ⟨n + 1, .step e chain⟩

-- Reaching a basic level at some finite depth. Forgetting the bound cannot
-- establish that a specific explanatory budget suffices.
open UnrealityOfTime.Reconstruction in
theorem UnrealityOfTime.Reconstruction.exists_depth_iff {T : Type} (a : Account X T) :
    (∃ n, reaches a n x) ↔ ∃ y, ReflTransGen (transfer a) x y ∧ a.basic y := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing x with
    | zero => exact ⟨x, .refl, h⟩
    | succ n ih =>
      rcases h with base | ⟨z, e, more⟩
      · exact ⟨x, .refl, base⟩
      obtain ⟨y, path, base⟩ := ih more
      exact ⟨y, path.head e, base⟩
  · rintro ⟨y, h, base⟩
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, base⟩
    | head e _ ih =>
      obtain ⟨n, more⟩ := ih
      exact ⟨n + 1, .inr ⟨_, e, more⟩⟩

-- Assertion needs a starting judgment and a separate rule for changing mode.
-- Only the within-mode comparisons form the path here.
open Assertion.Reconstruction in
theorem Assertion.Reconstruction.Reach.iff_comparison_path
    (linked : Bool) (basis : Basis) (m : Mode) (q : Job) (b : Bool) :
    Reach linked basis m q b ↔ ∃ s p, basis s p b ∧
      ReflTransGen (fun x y => comparison x y b) p q ∧ (s = m ∨ linked = true) := by
  rw [normal_form]
  constructor
  · exact fun ⟨s, p, seed, e, ok⟩ => ⟨s, p, seed, .single e, ok⟩
  · rintro ⟨s, p, seed, path, ok⟩
    refine ⟨s, p, seed, ?_, ok⟩
    clear ok
    induction path with
    | refl => cases b <;> simp [comparison]
    | tail _ e ih => exact compose ih e

-- The temporal restriction survives taking finite paths.
open Death.Reconstruction in
theorem Death.Reconstruction.forward_iff_paths (link : Link) :
    Forward link ↔ Forward (ReflTransGen link) := by
  constructor
  · intro h i j path
    exact Logic.Paths.forward (p := fun t => i ≤ t) path
      (fun a b e ih => Nat.le_trans ih (h a b e)) (Nat.le_refl i)
  · exact fun h i j e => h i j (.single e)

-- Silently closing a tolerance under nonempty paths would change the
-- judgment at every threshold strictly between zero and the size of the ship.
open ShipOfTheseus.Reconstruction in
theorem ShipOfTheseus.Reconstruction.closed_iff_threshold (n q : Nat) :
    (∀ s t : Stage n, TransGen (tolerates q) s t → tolerates q s t) ↔ q = 0 ∨ n ≤ q := by
  rw [← transitive_iff]
  constructor
  · exact fun h x _ z a b => h x z (.tail (.single a) b)
  · intro tr
    let _ : IsTrans (Stage n) (tolerates q) := ⟨fun _ _ _ => tr _ _ _⟩
    exact Relation.transGen_minimal (fun _ _ => id)

end Philosophy.Arguments
end
