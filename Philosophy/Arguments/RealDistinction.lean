module

public import Philosophy.Arguments.RealDistinction.Readings
public import Philosophy.Arguments.RealDistinction.Comparison

/-!
# Descartes — The real distinction of mind and body

For the extended usage test the actual bearers for real distinction.
-/

@[expose] public section
namespace Philosophy.Arguments.RealDistinction

namespace Revision

open Reconstruction Comparison

inductive Item where
  | stone (i : Bool)
  | mode (i : Bool)
open Item

abbrev State := (Bool → Prop) × (Bool → Prop)
def bearer (separate i : Bool) := separate && i
def live (lock : Bool) (w : State) (i : Bool) :=
  w.1 i ∧ (lock = true → w.1 (!i))

def model (sep lock : Bool) : Creation State Item Attribute where
  existsAt w x := match x with
    | stone i => live lock w i
    | mode i => live lock w (bearer sep i) ∧ w.2 i
  has _ _ f := f = Attribute.extension

def strict {W O F : Type} (m : Creation W O F) (x y : O) :=
  alone m x ∧ alone m y ∧ Separable m x y

def extended (sep lock : Bool) :=
  strict (model sep lock) (stone (bearer sep false)) (stone (bearer sep true))

theorem modes (s l : Bool) :
    Separable (model s l) (mode false) (mode true) ∧
    ¬ strict (model s l) (mode false) (mode true) := by
  have keep (i : Bool) : Without (model s l) (mode i) (mode (!i)) := by
    refine ⟨(fun _ => True,fun j => j = i),⟨⟨trivial,fun _ => trivial⟩,rfl⟩,?_⟩
    intro h
    have e : (!i) = i := h.2
    cases i <;> contradiction
  refine ⟨⟨keep false,keep true⟩,?_⟩
  rintro ⟨⟨w,h,only⟩,_⟩
  cases only (stone (bearer s false)) h.1

theorem stone_alone (s i : Bool) : alone (model s false) (stone i) := by
  refine ⟨(fun j => j = i,fun _ => False),⟨rfl,by simp⟩,?_⟩
  intro x h
  cases x with
  | stone j => exact congrArg stone h.1
  | mode _ => exact h.2.elim

theorem test (s l : Bool) : extended s l ↔ s = true ∧ l = false := by
  constructor
  · intro h
    have ne := apart_implies_distinct h.2.2.1
    cases s
    · exact (ne rfl).elim
    refine ⟨rfl,?_⟩
    cases l
    · rfl
    obtain ⟨w,a,b⟩ := h.2.2.1
    exact (b ⟨a.2 rfl,fun _ => a.1⟩).elim
  · rintro ⟨rfl,rfl⟩
    have keep (i : Bool) : Without (model true false) (stone i) (stone (!i)) := by
      obtain ⟨w,h,k⟩ := stone_alone true i
      refine ⟨w,h,fun z => ?_⟩
      have e := k (stone (!i)) z
      cases i <;> cases e
    exact ⟨stone_alone true false,stone_alone true true,keep false,keep true⟩

def need (m : Creation State Item Attribute) (i j : Bool) :=
  ∀ w, m.existsAt w (mode i) → m.existsAt w (stone j)

theorem locked (s i j : Bool) : need (model s true) i j := by
  intro w h
  have p := h.1
  change live true w (bearer s i) at p
  change live true w j
  cases e : bearer s i <;> rw [e] at p <;> cases j <;>
    first | exact p | exact ⟨p.2 rfl,fun _ => p.1⟩

-- Both modes belong to stone false. A further enabling condition
-- for the square makes another stone necessary for this mode.
def extra : Creation State Item Attribute :=
  {model false false with existsAt := fun w x =>
    (model false false).existsAt w x ∧ (x = mode true → w.1 true)}

theorem spurious :
    need extra false false ∧ need extra true false ∧ need extra true true ∧
    strict extra (stone false) (stone true) ∧ ¬ strict extra (stone false) (stone false) ∧
    (∃ w, extra.existsAt w (mode true)) := by
  have only (i : Bool) : alone extra (stone i) := by
    obtain ⟨w,h,k⟩ := stone_alone false i
    exact ⟨w,⟨h,by simp⟩,fun x a => k x a.1⟩
  have split (i : Bool) : Without extra (stone i) (stone (!i)) := by
    obtain ⟨w,h,k⟩ := only i
    exact ⟨w,h,fun p => by have e := k _ p; cases i <;> cases e⟩
  exact ⟨fun _ h => ⟨h.1.1,by simp⟩,fun _ h => ⟨h.1.1,by simp⟩,
    fun _ h => ⟨⟨h.2 rfl,by simp⟩,by simp⟩,
    ⟨only false,only true,split false,split true⟩,
    fun p => apart_implies_distinct p.2.2.1 rfl,
    (fun _ => True,fun _ => True),⟨⟨True.intro,fun _ => True.intro⟩,True.intro⟩,fun _ => True.intro⟩

theorem returned {W O F : Type} {m : Creation W O F} {x y : O} {d : Idea F} {g : F}
    (a : alone m x) (b : alone m y)
    (r : Realizes m x d) (n : d.denies g) (e : Essential m y g) :
    strict m x y := by
  have ne := (Comparison.one_way (e := d) r n e).1
  refine ⟨a,b,?_,?_⟩
  · obtain ⟨w,h,u⟩ := a
    exact ⟨w,h,fun t => ne (u y t).symm⟩
  · obtain ⟨w,h,u⟩ := b
    exact ⟨w,h,fun t => ne (u x t)⟩

theorem limited_modes (s l : Bool) :
    (∀ i, Essential (model s l) (stone i) Attribute.extension) ∧
    ∀ i d, ¬ complete false (model s l) (mode i) d := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  rintro i d ⟨_,⟨w,h,only⟩,_⟩
  cases only (stone (bearer s i)) h.1

end Revision

end Philosophy.Arguments.RealDistinction
end
