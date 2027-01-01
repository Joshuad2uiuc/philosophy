module

import Mathlib.Logic.Relation
import Philosophy.Arguments.Analyticity.Reconstruction
import Philosophy.Arguments.Apperception
import Philosophy.Arguments.Assertion.Reconstruction
import Philosophy.Arguments.Chariot.Readings
import Philosophy.Arguments.ChildAtTheWell.Reconstruction
import Philosophy.Arguments.ChineseRoom.Reconstruction
import Philosophy.Arguments.Conceivability.Comparison
import Philosophy.Arguments.Death.Reconstruction
import Philosophy.Arguments.Fission
import Philosophy.Arguments.InformativeIdentity.Readings
import Philosophy.Arguments.IntellectualistRegress.Reconstruction
import Philosophy.Arguments.Luminosity.Reconstruction
import Philosophy.Arguments.MemoryIdentity.Reconstruction
import Philosophy.Arguments.Naming.Reconstruction
import Philosophy.Arguments.Ontological.ScottKB
import Philosophy.Arguments.Preemption.Reconstruction
import Philosophy.Arguments.RealDistinction.Reconstruction
import Philosophy.Arguments.SecondWay.Reconstruction
import Philosophy.Arguments.ShipOfTheseus.Reconstruction
import Philosophy.Arguments.SkepticalTrilemma.Reconstruction
import Philosophy.Arguments.UnrealityOfTime.Reconstruction

/-!
# What counts as a path?

These two-way translations use the existing Mathlib closures. Each proof quantifies
over the original relation or model. A relation of causes, an information channel
and a relation of memory can share the induction rule while disagreeing on edges.
-/

namespace Reuse.Paths
open Philosophy.Arguments Relation

-- Each family supplies its own constructors and induction principle. Checking the
-- eliminator too ensures it cannot admit extra paths that the constructors omit.
variable {X : Type} {r : X → X → Prop} {x y : X}

private theorem directed {p : X → Prop}
    (zero : p x) (step : ∀ {a b}, p a → r a b → p b)
    (elim : ∀ {motive : ∀ z, p z → Prop}, motive x zero →
      (∀ {a b} (q : p a) (e : r a b), motive a q → motive b (step q e)) →
      ∀ {z} (h : p z), motive z h) :
    p y ↔ ReflTransGen r x y := by
  constructor
  · exact elim (motive := fun z _ => ReflTransGen r x z) .refl (fun _ e ih => .tail ih e)
  · intro h
    induction h with
    | refl => exact zero
    | tail _ e ih => exact step ih e

private theorem nonempty {E : Type*} {s : E → E → Prop} {u v : E} {p : E → Prop}
    (one : ∀ {b}, s u b → p b) (step : ∀ {a b}, p a → s a b → p b)
    (elim : ∀ {motive : ∀ z, p z → Prop}, (∀ {b} (e : s u b), motive b (one e)) →
      (∀ {a b} (q : p a) (e : s a b), motive a q → motive b (step q e)) →
      ∀ {z} (h : p z), motive z h) :
    p v ↔ TransGen s u v := by
  constructor
  · exact elim (motive := fun z _ => TransGen s u z) (fun e => .single e)
      (fun _ e ih => .tail ih e)
  · intro h
    induction h with
    | single e => exact one e
    | tail _ e ih => exact step ih e

private theorem reversible {p : X → X → Prop}
    (stay : ∀ a, p a a) (edge : ∀ {a b}, r a b → p a b)
    (back : ∀ {a b}, p a b → p b a) (join : ∀ {a b c}, p a b → p b c → p a c)
    (elim : ∀ {motive : ∀ a b, p a b → Prop}, (∀ a, motive a a (stay a)) →
      (∀ {a b} (e : r a b), motive a b (edge e)) →
      (∀ {a b} (h : p a b), motive a b h → motive b a (back h)) →
      (∀ {a b c} (h : p a b) (k : p b c), motive a b h → motive b c k → motive a c (join h k)) →
      ∀ {a b} (h : p a b), motive a b h) :
    p x y ↔ EqvGen r x y := by
  constructor
  · exact elim (motive := fun a b _ => EqvGen r a b) (.refl ·) (fun e => .rel _ _ e)
      (fun _ ih => .symm _ _ ih) (fun _ _ i j => .trans _ _ _ i j)
  · intro h
    induction h with
    | refl a => exact stay a
    | rel _ _ e => exact edge e
    | symm _ _ _ ih => exact back ih
    | trans _ _ _ _ _ i j => exact join i j

variable (r x y)

-- Zero or more directed steps.

example : Apperception.Revision.Includes r x y ↔ ReflTransGen r x y :=
  directed .whole (fun h e => .partOf h e) Apperception.Revision.Includes.rec

example : ChildAtTheWell.Reconstruction.Reached r x y ↔ ReflTransGen r x y :=
  directed .seed (fun h e => .extend h e) ChildAtTheWell.Reconstruction.Reached.rec

example : Conceivability.Comparison.Reach r x y ↔ ReflTransGen r x y :=
  directed .root (fun h e => .more h e) Conceivability.Comparison.Reach.rec

example : Luminosity.Reconstruction.Path r x y ↔ ReflTransGen r x y :=
  directed .here (fun h e => .next h e) Luminosity.Reconstruction.Path.rec

example : Naming.Reconstruction.Path r x y ↔ ReflTransGen r x y :=
  directed .here (fun h e => .next h e) Naming.Reconstruction.Path.rec

example : Ontological.ScottKB.Frames.Reach r x y ↔ ReflTransGen r x y :=
  directed .refl (fun h e => .step h e) Ontological.ScottKB.Frames.Reach.rec

example : RealDistinction.Reconstruction.Reaches r x y ↔ ReflTransGen r x y :=
  directed .self (fun h e => .step h e) RealDistinction.Reconstruction.Reaches.rec

example : SkepticalTrilemma.Reconstruction.Reach r x y ↔ ReflTransGen r x y :=
  directed .here (fun h e => .step h e) SkepticalTrilemma.Reconstruction.Reach.rec

-- These two grow a path at its first edge.

example : ChineseRoom.Reconstruction.Path r x y ↔ ReflTransGen r x y := by
  constructor
  · intro h
    induction h with
    | stay => exact .refl
    | via e _ ih => exact .head e ih
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact .stay _
    | head e _ ih => exact .via e ih

example : SecondWay.Reconstruction.Route r x y ↔ ReflTransGen r x y := by
  constructor
  · intro h
    induction h with
    | same => exact .refl
    | step e _ ih => exact .head e ih
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact .same _
    | head e _ ih => exact .step e ih

-- At least one directed edge.

example : Chariot.Exchange.Chain r x y ↔ TransGen r x y :=
  nonempty (fun e => .first e) (fun h e => .more h e) Chariot.Exchange.Chain.rec

example : Fission.Revision.Path r x y ↔ TransGen r x y :=
  nonempty (fun e => .link e) (fun h e => .next h e) Fission.Revision.Path.rec

example {E : Type*} (s : E → E → Prop) (a b : E) :
    Preemption.Reconstruction.Chain s a b ↔ TransGen s a b :=
  nonempty (fun e => .edge e) (fun h e => .step h e) Preemption.Reconstruction.Chain.rec

open Fission.Reconstruction in
example (g : Life X) : Continuous g x y ↔ TransGen (Direct g) x y :=
  nonempty (fun e => .step e) (fun h e => .add h e) Fission.Reconstruction.Continuous.rec

-- Equivalence closure permits reversing an edge.

example : Analyticity.Reconstruction.Path r x y ↔ EqvGen r x y :=
  reversible (.id ·) (fun e => .step e) (fun h => .turn h) (fun h i => .join h i)
    Analyticity.Reconstruction.Path.rec

example : Apperception.Reconstruction.Path r x y ↔ EqvGen r x y :=
  reversible (.stay ·) (fun e => .link e) (fun h => .reverse h) (fun h i => .chain h i)
    Apperception.Reconstruction.Path.rec

example : InformativeIdentity.Exchange.Path r x y ↔ EqvGen r x y :=
  reversible (.here ·) (fun e => .link e) (fun h => .back h) (fun h i => .via h i)
    InformativeIdentity.Exchange.Path.rec

open MemoryIdentity.Reconstruction in
example (h : History X) : Linked h x y ↔ EqvGen h.recalls x y :=
  reversible (.refl ·) (fun e => .step e) (fun h => .symm h) (fun h i => .trans h i)
    MemoryIdentity.Reconstruction.Linked.rec

-- Conceivability.Linked uses a derived edge. Two worlds share a predecessor.
example : Conceivability.Comparison.Linked r x y ↔
    ReflTransGen (fun b c => ∃ a, r a b ∧ r a c) x y := by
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
example {P : Type} (s : Practice X P) :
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
example {T : Type} (a : Account X T) :
    (∃ n, reaches a n x) ↔ ∃ y, ReflTransGen (transfer a) x y ∧ a.basic y := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing x with
    | zero => exact ⟨x, .refl, h⟩
    | succ n ih =>
      rcases h with base | ⟨z, e, more⟩
      · exact ⟨x, .refl, base⟩
      obtain ⟨y, path, base⟩ := ih z more
      exact ⟨y, path.head e, base⟩
  · rintro ⟨y, h, base⟩
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, base⟩
    | head e _ ih =>
      obtain ⟨n, more⟩ := ih
      exact ⟨n+1, .inr ⟨_, e, more⟩⟩

-- Pointwise grounding is the induction principle for predecessors.
example : SecondWay.Reconstruction.Grounded r x ↔ Acc r x := by
  constructor
  · exact fun h => h (Acc r) (fun a ih => .intro a ih)
  · intro acc p step
    induction acc with
    | intro a _ ih => exact step a ih

-- Assertion needs a starting judgment and a separate rule for changing mode.
-- Only the within-mode comparisons form the path here.
open Assertion.Reconstruction in
example (linked : Bool) (basis : Basis) (m : Mode) (q : Job) (b : Bool) :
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
example (link : Link) : Forward link ↔ Forward (ReflTransGen link) := by
  constructor
  · intro h i j path
    induction path with
    | refl => exact Nat.le_refl _
    | tail _ e ih => exact Nat.le_trans ih (h _ _ e)
  · exact fun h i j e => h i j (.single e)

-- Silently closing a tolerance under nonempty paths would change the
-- judgment at every threshold strictly between zero and the size of the ship.
open ShipOfTheseus.Reconstruction in
example (n q : Nat) :
    (∀ s t : Stage n, TransGen (tolerates q) s t → tolerates q s t) ↔ q = 0 ∨ n ≤ q := by
  rw [← transitive_iff]
  constructor
  · exact fun h x _ z a b => h x z (.tail (.single a) b)
  · intro tr x y h
    induction h with
    | single e => exact e
    | tail _ e ih => exact tr _ _ _ ih e

-- The boundary cases distinguish the three proposed targets.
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

end Reuse.Paths
