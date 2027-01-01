module

public import Philosophy.Arguments.Noncontradiction.Reconstruction

/-!
# Aristotle — Noncontradiction

A true essential predication excludes its negation in the same case.
-/

@[expose] public section
namespace Philosophy.Arguments.Noncontradiction

namespace Comparison
open Reconstruction

variable {X : Type}
abbrev View := Bool → Bool
def persistent : View := fun _ => false
def exclusion : View := fun _ => true
def admits (v : View) (kind : Bool) (r : X → X → Prop) (m d : X → Value) :=
  (∀ x, r x x) ∧ Signifies m d ∧ Stable r d ∧ (v kind = true → Countercase r d)

def bars (v : View) (kind : Bool) :=
  ∀ {A : Type} (r : A → A → Prop) m d, admits v kind r m d →
    ∀ x, (m x).yes = true → (m x).no ≠ true

theorem supported (v : View) (k : Bool) :
    admits v k (@Eq Bool) (fun _ => positive) (fun _ => positive) := by
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl, fun _ _ e => Bool.noConfusion e⟩

theorem keep (v : View) (k : Bool) (r : X → X → Prop) (m d : X → Value)
    (a : admits v k r m d) (x y : X) (p : (m x).yes = true) (h : r x y) :
    (d y).yes = true := by
  rw [a.2.1 x] at p
  exact a.2.2.1 x p y h

theorem initial :
    ¬bars persistent true ∧ ¬bars persistent false ∧
    bars exclusion true ∧ bars exclusion false := by
  have overlap : ∀ k, ¬bars persistent k := by
    intro k b
    exact b Definition.related Definition.human Definition.defining
      ⟨Definition.overlap.2.2.1,Definition.overlap.1,Definition.overlap.2.2.2.2.1,
       fun e => Bool.noConfusion e⟩ _ Definition.overlap.2.2.2.2.2.2.1.1
        Definition.overlap.2.2.2.2.2.2.1.2
  have ban : ∀ k, bars exclusion k := by
    intro k A r m d a x h n
    exact elenchus r m d a.2.1 a.2.2.1 (a.2.2.2 rfl) x ⟨h,n⟩
  exact ⟨overlap true,overlap false,ban true,ban false⟩

def opposed (v : View) :=
  ∀ {A : Type} (r : A → A → Prop) m d, admits v true r m d →
    ∀ x, ¬ ((m x).yes = true ∧ (neg (m x)).yes = true)

def exactOne (v : View) (requireAnswer : Bool) :=
  ∀ {A : Type} (r : A → A → Prop) m d, admits v true r m d →
    ∀ x, (requireAnswer = true → Answered (m x)) →
      Answered (m x) ∧ ¬Glut (m x)

theorem receiver (v : View) :
    (opposed v ↔ bars v true) ∧ (exactOne v true ↔ bars v true) ∧ ¬exactOne v false := by
  refine ⟨⟨fun h _ r m d a x p n => h r m d a x ⟨p,n⟩,
    fun h _ r m d a x z => h r m d a x z.1 z.2⟩,⟨?_,?_⟩,?_⟩
  · intro h A r m d a x p n
    exact (h r m d a x (fun _ => .inl p)).2 ⟨p,n⟩
  · intro h A r m d a x e
    exact ⟨e rfl,fun z => h r m d a x z.1 z.2⟩
  · intro h
    have k := h (@Eq Bool) (fun _ => neither) (fun _ => neither)
      ⟨fun _ => rfl,fun _ => rfl,fun _ a _ _ => a,fun _ _ a => Bool.noConfusion a⟩
      true (fun a => Bool.noConfusion a)
    rcases k.1 with e | e <;> cases e

theorem other (v : View) :
    ∃ m d : Bool → Value, admits v true Eq m d ∧
      (m true).yes = true ∧ (neg (m false)).yes = true := by
  let m := fun x : Bool => if x then positive else negative
  refine ⟨m,m,⟨fun _ => rfl,fun _ => rfl,?_,?_⟩,rfl,rfl⟩
  · intro x a y e
    exact e ▸ a
  · intro _ x h
    refine ⟨x,rfl,?_⟩
    cases x <;> first | rfl | cases h

def restricted : View := fun essential => essential

theorem boundary_of_use (v : View) (k : Bool) : bars v k ↔ v k = true := by
  constructor
  · intro h
    cases e : v k
    · exact (h (@Eq Bool) (fun _ => both) (fun _ => both)
        ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,
        fun g => Bool.noConfusion (e.symm.trans g)⟩ true rfl rfl).elim
    · rfl
  · intro e A r m d a x p n
    exact elenchus r m d a.2.1 a.2.2.1 (a.2.2.2 e) x ⟨p,n⟩

theorem final_rows (v : View) :
    (bars v true ↔ v true = true) ∧ (bars v false ↔ v false = true) ∧
    (opposed v ↔ v true = true) ∧ (exactOne v true ↔ v true = true) ∧
    ¬exactOne v false :=
  ⟨boundary_of_use v _,boundary_of_use v _, (receiver v).1.trans (boundary_of_use v _),
    (receiver v).2.1.trans (boundary_of_use v _), (receiver v).2.2⟩

theorem revision :
    bars restricted true ∧ ¬bars restricted false ∧ opposed restricted ∧
    ¬exactOne restricted false ∧ exactOne restricted true := by
  simp only [(final_rows restricted).1,(final_rows restricted).2.1,
    (final_rows restricted).2.2.1,(final_rows restricted).2.2.2.1]
  exact ⟨rfl,Bool.noConfusion,rfl,(receiver _).2.2,rfl⟩

def jointBan (v : View) (i j : Bool) :=
  ∀ {A : Type} (r : A → A → Prop) m d p e, admits v i r m d →
    admits v j r p e → ∀ x, ¬Glut (conj (m x) (p x))

theorem composition_test (v : View) (i j : Bool) :
    jointBan v i j ↔ v i = true ∧ v j = true := by
  have bad : ∀ k, v k ≠ true →
      admits v k (@Eq Bool) (fun _ => both) (fun _ => both) :=
    fun _ h => ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun u => (h u).elim⟩
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro g
      exact h Eq _ _ _ _ (bad i g) (supported v j) true ⟨rfl,rfl⟩
    · apply Classical.byContradiction
      intro g
      exact h Eq _ _ _ _ (supported v i) (bad j g) true ⟨rfl,rfl⟩
  · rintro ⟨l,u⟩ A r m d p e a b x ⟨y,n⟩
    simp only [conj,Bool.and_eq_true,Bool.or_eq_true] at y n
    rcases n with z|z
    · exact (boundary_of_use _ _).mpr l r m d a x y.1 z
    · exact (boundary_of_use _ _).mpr u r p e b x y.2 z

theorem pale_human :
    jointBan restricted true true ∧ ¬jointBan restricted true false := by
  rw [composition_test,composition_test]
  simp [restricted]
end Comparison

end Philosophy.Arguments.Noncontradiction
end
