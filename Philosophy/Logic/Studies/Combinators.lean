module

public import Init

/-!
# Computing with S and K

Only application binds subterms together. A variable is always free.
One step can take place in either child of an application. Many steps
include zero steps. No symmetry or extensionality rule is built in.

The marked variable in a bracket body models one lambda binder. After
translation, eliminating that binder is ordinary combinatory reduction.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Combinators

inductive Term (V : Type) where
  | var (x : V)
  | K
  | S
  | app (f a : Term V)
open Term

variable {V : Type}
local infixl:75 " ·ₐ " => Term.app

/-- Root contractions and their closure under application. -/
inductive Step : Term V → Term V → Prop where
  | discard (a b) : Step (K ·ₐ a ·ₐ b) a
  | distribute (f g a) : Step (S ·ₐ f ·ₐ g ·ₐ a) (f ·ₐ a ·ₐ (g ·ₐ a))
  | left {f g} (s : Step f g) (a) : Step (f ·ₐ a) (g ·ₐ a)
  | right (f) {a b} (s : Step a b) : Step (f ·ₐ a) (f ·ₐ b)

inductive Reduces : Term V → Term V → Prop where
  | refl (t) : Reduces t t
  | next {t u v} (s : Step t u) (tail : Reduces u v) : Reduces t v

variable {a b c f g : Term V}

theorem Step.reduces (s : Step a b) : Reduces a b :=
  .next s (.refl _)

theorem Reduces.trans (r : Reduces a b) (s : Reduces b c) : Reduces a c := by
  induction r with
  | refl => exact s
  | next t _ ih => exact .next t (ih s)

theorem Reduces.left (r : Reduces f g) (x : Term V) :
    Reduces (f ·ₐ x) (g ·ₐ x) := by
  induction r with
  | refl => exact .refl _
  | next s _ ih => exact .next (.left s _) ih

theorem Reduces.right (r : Reduces a b) (t : Term V) :
    Reduces (t ·ₐ a) (t ·ₐ b) := by
  induction r with
  | refl => exact .refl _
  | next s _ ih => exact .next (.right _ s) ih

theorem Reduces.app (l : Reduces f g) (r : Reduces a b) :
    Reduces (f ·ₐ a) (g ·ₐ b) :=
  (l.left _).trans (r.right _)

/-- No occurrence of a fully applied S or K can contract. -/
def Normal (a : Term V) : Prop := ∀ {b}, Step a b → False

theorem Normal.unique (h : Normal a) (r : Reduces a b) : a = b := by
  cases r with
  | refl => rfl
  | next s => exact (h s).elim

theorem normal_k : Normal (K : Term V) := by
  intro b s
  cases s

theorem normal_partial_k (h : Normal a) : Normal (K ·ₐ a) := by
  intro b s
  cases s with
  | left step => cases step
  | right _ step => exact h step

theorem normal_partial_s (h : Normal a) (k : Normal b) : Normal (S ·ₐ a ·ₐ b) := by
  intro c s
  cases s with
  | right _ step => exact k step
  | left step =>
    cases step with
    | left u => cases u
    | right _ u => exact h u

def identity : Term V := S ·ₐ K ·ₐ K

theorem first_returned (t x : Term V) : Reduces (S ·ₐ K ·ₐ t ·ₐ x) x :=
  .next (.distribute _ _ _) (.next (.discard _ _) (.refl _))

theorem identity_applied (x : Term V) : Reduces (identity ·ₐ x) x :=
  first_returned _ _

/-- S K K and S K (K K) agree after application. Neither reduces to the other. -/
theorem identity_observations :
    let other : Term V := S ·ₐ K ·ₐ (K ·ₐ K)
    (∀ x, Reduces (identity ·ₐ x) x ∧ Reduces (other ·ₐ x) x) ∧
      Normal (identity : Term V) ∧ Normal other ∧ ¬ Reduces identity other ∧ ¬ Reduces other identity := by
  intro other
  have h : Normal (identity : Term V) := normal_partial_s normal_k normal_k
  have k : Normal other := normal_partial_s normal_k (normal_partial_k normal_k)
  have diff : identity ≠ other := by simp [other, identity]
  exact ⟨fun x => ⟨identity_applied x, first_returned _ _⟩, h, k,
    fun r => diff (h.unique r), fun r => diff (k.unique r).symm⟩

/-- The distinguished variable is `none`. All the other names survive
abstraction. Using S even on constant applications keeps the recursion local. -/
def bracket : Term (Option V) → Term V
  | var none => identity
  | var (some x) => K ·ₐ var x
  | K => K ·ₐ K
  | S => K ·ₐ S
  | app f a => S ·ₐ bracket f ·ₐ bracket a

/-- Substitute into the marked positions of a body without any other binders. -/
def instantiate (x : Term V) : Term (Option V) → Term V
  | var none => x
  | var (some y) => var y
  | K => K
  | S => S
  | app f a => instantiate x f ·ₐ instantiate x a

/-- One beta contractum can be reached solely by S and K steps. -/
theorem bracket_applied (body : Term (Option V)) (x : Term V) :
    Reduces (bracket body ·ₐ x) (instantiate x body) := by
  induction body with
  | var v =>
    cases v with
    | none => exact identity_applied x
    | some y => exact (Step.discard (var y) x).reduces
  | K => exact (Step.discard K x).reduces
  | S => exact (Step.discard S x).reduces
  | app _ _ ih jh => exact .next (.distribute _ _ _) (ih.app jh)

/-- The abstraction of x applied to itself. -/
def duplicate : Term V := bracket (var none ·ₐ var none)

/-- Retain a leading S contraction to distinguish looping from zero steps. -/
theorem duplicate_steps (x : Term V) :
    Step (duplicate ·ₐ x) (identity ·ₐ x ·ₐ (identity ·ₐ x)) ∧
      Reduces (identity ·ₐ x ·ₐ (identity ·ₐ x)) (x ·ₐ x) :=
  ⟨.distribute _ _ _, (identity_applied x).app (identity_applied x)⟩

/-- A term that, applied to itself, feeds that self-application to f. -/
def diagonal (f : Term V) : Term V := S ·ₐ (K ·ₐ f) ·ₐ duplicate

def fixed (f : Term V) : Term V := diagonal f ·ₐ diagonal f

theorem fixed_unfolds (f : Term V) : Reduces (fixed f) (f ·ₐ fixed f) := by
  have dup := bracket_applied (var none ·ₐ var none) (diagonal f)
  exact .next (.distribute _ _ _) ((Step.discard f _).reduces.app dup)

/-- A constant function can discard a looping argument in a single step.
Reducing that same argument first admits a nonempty cycle. -/
theorem reduction_choice (x : Term V) (h : Normal x) :
    let t := K ·ₐ x ·ₐ (duplicate ·ₐ duplicate)
    (Step t x ∧ Normal x) ∧ ∃ u, Step t u ∧ u ≠ t ∧ Reduces u t := by
  intro t
  obtain ⟨start, rest⟩ := duplicate_steps (duplicate : Term V)
  refine ⟨⟨.discard _ _, h⟩, _, .right _ start, ?_, rest.right _⟩
  simp [t, duplicate, bracket, identity]

end Philosophy.Logic.Studies.Combinators
