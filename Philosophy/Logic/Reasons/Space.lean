module

public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Set.Basic

/-!
# Finite candidates and representatives of implicational roles

Ulf Hlobil, ch. 5 in Hlobil and Brandom, *Reasons for Logic, Logic for
Reasons* (2025), §5.1, especially Definitions 64–70.
This reconstruction represents the two
sides of a candidate by distinct tags. A candidate can have empty sides or
the same bearer on both sides. The frame specifies which candidates are good.
There is no evaluation of the bearers as true or false.

We work directly on representatives. Equality of robustness ranges is the
test for sameness of role. `robust_adjoin` and `robust_union` justify computing
on representatives. We restrict the representatives used as interpretations
to families closed under binary union of their candidates. This makes
adjunction idempotent even before passing to role equivalence. For a related
algebraic treatment of the three-way combination in `Family.branch`, see
Kristopher Brown, *A Category-theoretic Reconstruction of Logical Expressivism*,
§4, Lemma 4.2 (arXiv:2605.24796).
-/

@[expose] public section
namespace Philosophy.Logic.Reasons

/-- Left and right occurrences of a bearer. -/
inductive Signed (α : Type*) where
  | left (a : α)
  | right (a : α)
  deriving DecidableEq

abbrev Sequent (α : Type*) := Finset (Signed α)
abbrev Base (α : Type*) := Sequent α → Prop

variable {α : Type*} [DecidableEq α]

/-- The range of subjunctive robustness of a family of candidates. -/
def Robust (I : Base α) (F : Set (Sequent α)) (c : Sequent α) : Prop :=
  ∀ s ∈ F, I (s ∪ c)

/-- All pairwise unions, representing adjunction. -/
def adjoin (F G : Set (Sequent α)) : Set (Sequent α) :=
  {s | ∃ f ∈ F, ∃ g ∈ G, f ∪ g = s}

variable {I : Base α} {F G F' G' : Set (Sequent α)}

theorem robust_adjoin_iff {c : Sequent α} :
    Robust I (adjoin F G) c ↔ ∀ g ∈ G, Robust I F (g ∪ c) := by
  constructor
  · intro h g hg f hf
    rw [← Finset.union_assoc]
    exact h _ ⟨f, hf, g, hg, rfl⟩
  · rintro h _ ⟨f, hf, g, hg, rfl⟩
    rw [Finset.union_assoc]
    exact h g hg f hf

theorem adjoin_comm (F G : Set (Sequent α)) : adjoin F G = adjoin G F := by
  ext s
  constructor <;> rintro ⟨f, hf, g, hg, rfl⟩ <;> exact ⟨g, hg, f, hf, Finset.union_comm ..⟩

theorem robust_adjoin (h : Robust I F = Robust I F') (k : Robust I G = Robust I G') :
    Robust I (adjoin F G) = Robust I (adjoin F' G') := by
  have first (X Y Z : Set (Sequent α)) (eq : Robust I X = Robust I Y) :
      Robust I (adjoin X Z) = Robust I (adjoin Y Z) := by
    funext c
    simp only [robust_adjoin_iff, eq]
  rw [first _ _ G h, adjoin_comm F' G, first _ _ F' k, adjoin_comm G' F']

theorem robust_union_iff {c : Sequent α} :
    Robust I (F ∪ G) c ↔ Robust I F c ∧ Robust I G c := by
  constructor
  · exact fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩
  · rintro ⟨a, b⟩ x (hx | hx)
    · exact a x hx
    · exact b x hx

/-- Symjunction is union at the level of representatives. -/
theorem robust_union (h : Robust I F = Robust I F') (k : Robust I G = Robust I G') :
    Robust I (F ∪ G) = Robust I (F' ∪ G') := by
  funext c
  simp only [robust_union_iff, h, k]

/-- Definition 68's test over all representatives reduces to checking one family. -/
theorem all_representatives_iff :
    (∀ G, Robust I G = Robust I F → ∀ s ∈ G, I s) ↔ ∀ s ∈ F, I s := by
  refine ⟨fun h => h F rfl, ?_⟩
  intro h G eq s hs
  have good : Robust I G ∅ := by
    rw [eq]
    simpa [Robust] using h
  simpa using good s hs

/-- A representative with the closure needed for finite set contexts. -/
structure Family (α : Type*) [DecidableEq α] where
  members : Set (Sequent α)
  closed : ∀ {x y}, x ∈ members → y ∈ members → x ∪ y ∈ members

namespace Family

theorem ext {X Y : Family α} (eq : X.members = Y.members) : X = Y := by
  cases X
  cases Y
  cases eq
  rfl

def single (s : Sequent α) : Family α where
  members := {s}
  closed := by
    intro x y hx hy
    simp only [Set.mem_singleton_iff, show x = s from hx, show y = s from hy,
      Finset.union_self]

def join (X Y : Family α) : Family α where
  members := adjoin X.members Y.members
  closed := by
    rintro _ _ ⟨x, hx, y, hy, rfl⟩ ⟨z, hz, w, hw, rfl⟩
    refine ⟨x ∪ z, X.closed hx hz, y ∪ w, Y.closed hy hw, ?_⟩
    ac_rfl

/-- The three alternatives used by [L→], [L∨] and [R∧]. -/
def branch (X Y : Family α) : Family α where
  members := X.members ∪ (Y.members ∪ (join X Y).members)
  closed := by
    rintro _ _ (hx | hy | ⟨x, hx, y, hy, rfl⟩) (hz | hw | ⟨z, hz, w, hw, rfl⟩)
    · exact .inl (X.closed hx hz)
    · exact .inr (.inr ⟨_, hx, _, hw, rfl⟩)
    · exact .inr (.inr ⟨_, X.closed hx hz, _, hw, by ac_rfl⟩)
    · exact .inr (.inr ⟨_, hz, _, hy, Finset.union_comm ..⟩)
    · exact .inr (.inl (Y.closed hy hw))
    · exact .inr (.inr ⟨_, hz, _, Y.closed hy hw, by ac_rfl⟩)
    · exact .inr (.inr ⟨_, X.closed hx hz, _, hy, by ac_rfl⟩)
    · exact .inr (.inr ⟨_, hx, _, Y.closed hy hw, by ac_rfl⟩)
    · exact .inr (.inr ⟨_, X.closed hx hz, _, Y.closed hy hw, by ac_rfl⟩)

theorem join_assoc (X Y Z : Family α) : join (join X Y) Z = join X (join Y Z) := by
  apply ext
  ext s
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, (Finset.union_assoc ..).symm⟩
  · rintro ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, Finset.union_assoc ..⟩

theorem join_idem (X : Family α) : join X X = X := by
  apply ext
  ext s
  constructor
  · rintro ⟨_, hx, _, hy, rfl⟩
    exact X.closed hx hy
  · exact fun h => ⟨s, h, s, h, Finset.union_self _⟩

theorem join_comm (X Y : Family α) : join X Y = join Y X := ext (adjoin_comm ..)

instance : Std.Commutative (join (α := α)) := ⟨join_comm⟩
instance : Std.Associative (join (α := α)) := ⟨join_assoc⟩
instance : Std.IdempotentOp (join (α := α)) := ⟨join_idem⟩

theorem join_single (x y : Sequent α) :
    join (single x) (single y) = single (x ∪ y) := by
  apply ext
  ext s
  simp [join, adjoin, single, eq_comm]

end Family

/-- Our criterion for when a role admits a union-closed representative.
The property is exact at the level of roles. The original family itself may
lack closure. In the forward direction collect every candidate that is good
in every context in the original robustness range. -/
theorem closed_representative_iff :
    Robust I (adjoin F F) = Robust I F ↔
      ∃ X : Family α, Robust I X.members = Robust I F := by
  constructor
  · intro idem
    let S : Set (Sequent α) := {x | ∀ c, Robust I F c → I (x ∪ c)}
    have contains : F ⊆ S := fun x hx c h => h x hx
    have closed : ∀ {x y}, x ∈ S → y ∈ S → x ∪ y ∈ S := by
      intro x y hx hy c hc
      rw [Finset.union_assoc]
      apply hx
      intro z hz
      rw [Finset.union_left_comm]
      apply hy
      have two : Robust I (adjoin F F) c := idem.symm ▸ hc
      exact robust_adjoin_iff.mp two z hz
    refine ⟨⟨S, closed⟩, ?_⟩
    funext c
    exact propext ⟨fun h x hx => h x (contains hx), fun h x hx => hx c h⟩
  · rintro ⟨X, h⟩
    rw [← h, ← robust_adjoin h h]
    change Robust I (Family.join X X).members = Robust I X.members
    rw [Family.join_idem]

end Philosophy.Logic.Reasons
end
