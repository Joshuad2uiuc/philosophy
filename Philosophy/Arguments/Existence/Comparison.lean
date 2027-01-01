module

public import Philosophy.Arguments.Existence.Reconstruction

/-!
# Kant — Existence and the ontological proof

A model fitting the description with a witness does not establish actual existence absent a
bridge to possibility in this model.
-/

@[expose] public section
namespace Philosophy.Arguments.Existence

namespace Comparison
open Reconstruction
variable {W I : Type}
structure Model (W I : Type) where
  stock : Property W I
  concept : Property W I
  inhabited : ∀ w, ∃ x, stock x w

def named (m : Model W I) (x : I) (w : W) := m.concept x w ∧ m.stock x w
def instanceAt (m : Model W I) (w : W) := ex (named m) w
def persistence (m : Model W I) (r : Access W) :=
  ∀ w x, named m x w → box r (named m x) w
def universal : Access W := fun _ _ => True

theorem return_step (r : Access W) (sym : B r) (m : Model W I) (p : persistence m r)
    (w : W) (h : dia r (instanceAt m) w) : instanceAt m w := by
  obtain ⟨v,a,x,b⟩ := h
  exact ⟨x,p v x b w (sym w v a)⟩

theorem rigid (s : Property W I) (p : I → Prop) (h : ∀ w, ∃ x, s x w) (w : W) :
    instanceAt ⟨s,fun x _ => p x,h⟩ w ↔ instantiated s p w := Iff.rfl

theorem same_person (m : Model W I) (p : persistence m universal) (w : W) :
    dia universal (instanceAt m) w ↔ ∃ x, ∀ u, named m x u := by
  constructor
  · rintro ⟨v,_,x,h⟩
    exact ⟨x,fun u => p v x h u trivial⟩
  exact fun ⟨x,h⟩ => ⟨w,trivial,x,h w⟩
abbrev M := Model Bool Bool
abbrev Family := M → Prop
def exemplified (m : M) := ∃ v, instanceAt m v
def consistent (k : Family) := ∃ m, k m ∧ exemplified m
def allHere (m : M) := ∃ x, ∀ w, named m x w
def divine (m : M) := persistence m universal
def qualitative (m : M) := ∀ w x, named m x w → ∀ v, m.stock x v → m.concept x v
def passage (k : Family) := ∀ m, k m → consistent k → exemplified m
abbrev Rule := Family → Prop
def loans (k : Family) := (∀ m, k m → divine m) ∧ passage k
def marks (k : Family) := ∀ m, k m → qualitative m

def full : M := ⟨fun _ _ => True,fun _ _ => True,fun _ => ⟨false,trivial⟩⟩
def rotate : Property Bool Bool := fun x w => x = w
def empty : M := ⟨rotate,fun x _ => ∀ v, rotate x v,fun w => ⟨w,rfl⟩⟩
def changing : M := ⟨rotate,fun x _ => x = true,fun w => ⟨w,rfl⟩⟩
def single (m : M) : Family := fun t => t = m
def both (m n : M) : Family := fun t => t = m ∨ t = n

theorem miss : ¬ exemplified empty := by
  rintro ⟨_,x,h,_⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

theorem sample : exemplified full ∧ divine full ∧ divine empty ∧
    exemplified changing ∧ ¬ instanceAt changing false ∧ qualitative changing := by
  refine ⟨⟨false,false,trivial,trivial⟩,fun _ _ _ _ _ => ⟨trivial,trivial⟩,
    fun w x k => (miss ⟨w,x,k⟩).elim,⟨true,true,rfl,rfl⟩,?_,fun _ _ k _ _ => k.1⟩
  rintro ⟨x,h,e⟩
  exact Bool.false_ne_true (e.symm.trans h)

theorem families : loans (single full) ∧ loans (single empty) ∧ marks (single changing) ∧
    consistent (single full) ∧ ¬ consistent (single empty) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,⟨_,rfl,sample.1⟩,?_⟩
  · rintro _ rfl
    exact sample.2.1
  · rintro _ rfl _; exact sample.1
  · rintro _ rfl; exact sample.2.2.1
  · rintro _ _ ⟨_,rfl,h⟩; exact (miss h).elim
  · rintro _ rfl; exact sample.2.2.2.2.2
  rintro ⟨_,rfl,h⟩; exact miss h

def angles (m : M) (q : Property Bool Bool) := ∀ x w, named m x w → q x w
def triangle := ∀ (m : M) q, angles m q → instanceAt m false
def kept := ∀ (m : M) q, angles m q → instanceAt m false →
  ∃ x, named m x false ∧ q x false
def sum := ∀ (s : Property Bool Bool) (d : Bool → Prop), (∀ w, ∃ x, s x w) →
  (∃ x, ∀ y, d y ↔ y = x) → (∃ v, instantiated s d v) → instantiated s d false

theorem ordinary : ¬ triangle ∧ kept ∧ ¬ sum := by
  refine ⟨fun h => miss ⟨_,h empty (fun _ _ => True) (by simp [angles])⟩,?_,?_⟩
  · rintro m q law ⟨x,h⟩
    exact ⟨x,h,law x false h⟩
  intro k
  exact sample.2.2.2.2.1 (k rotate (fun x => x = true) (fun w => ⟨w,rfl⟩)
    ⟨true,fun _ => Iff.rfl⟩ ⟨true,true,rfl,rfl⟩)

def bare (r : Rule) := ∀ k, r k → ∀ m, k m → instanceAt m false
def possible (r : Rule) := ∀ k, r k → passage k
def leibniz (r : Rule) := ∀ k, r k → ∀ m, k m → consistent k → instanceAt m false
def within (r : Rule) := ∀ k, r k → ∀ m, k m → exemplified m → instanceAt m false
def common (r : Rule) := ∀ k, r k → ∀ m, k m → exemplified m → allHere m

theorem home (m : M) (p : divine m) (e : exemplified m) : allHere m := by
  obtain ⟨w,h⟩ := e
  exact (same_person m p false).mp ⟨w,trivial,h⟩

theorem first :
    ¬ triangle ∧ kept ∧ ¬ sum ∧ ¬ bare loans ∧ possible loans ∧ leibniz loans ∧
    within loans ∧ common loans := by
  obtain ⟨a,b,c⟩ := ordinary
  have s : common loans := fun _ h m k => home m (h.1 m k)
  have w : within loans := by
    intro k h m p e
    obtain ⟨x,d⟩ := s k h m p e
    exact ⟨x,d false⟩
  exact ⟨a,b,c,fun h => miss ⟨_,h _ families.2.1 _ rfl⟩,fun _ h => h.2,
    fun k h m p e => w k h m p (h.2 m p e),w,s⟩

theorem second :
    ¬ triangle ∧ kept ∧ ¬ sum ∧ ¬ bare marks ∧ ¬ possible marks ∧ ¬ leibniz marks ∧
    ¬ within marks ∧ ¬ common marks := by
  obtain ⟨a,b,c⟩ := ordinary
  have k : marks (both empty full) := by
    rintro m (rfl|rfl)
    · exact fun _ _ h _ _ => h.1
    exact fun _ _ _ _ _ => trivial
  have e : consistent (both empty full) := ⟨full,.inr rfl,sample.1⟩
  obtain ⟨_,_,_,t,n,_⟩ := sample
  have s := families.2.2.1
  refine ⟨a,b,c,fun h => n (h _ s _ rfl),fun h => miss (h _ k _ (.inl rfl) e),
    fun h => miss ⟨_,h _ k _ (.inl rfl) e⟩,fun h => n (h _ s _ rfl t),?_⟩
  intro h
  obtain ⟨x,d⟩ := h _ s _ rfl t
  exact n ⟨x,d false⟩
def inside (k : Family) := ∀ m, k m → divine m

theorem comparison : inside (both empty full) ∧ consistent (both empty full) ∧
    ¬ passage (both empty full) := by
  have e : consistent (both empty full) := ⟨full,.inr rfl,sample.1⟩
  refine ⟨?_,e,fun k => miss (k empty (.inl rfl) e)⟩
  rintro _ (rfl|rfl)
  · exact sample.2.2.1
  exact sample.2.1

theorem third :
    ¬ triangle ∧ kept ∧ ¬ sum ∧ ¬ bare inside ∧ ¬ possible inside ∧ ¬ leibniz inside ∧
    within inside ∧ common inside := by
  obtain ⟨a,b,c⟩ := ordinary
  obtain ⟨k,e,p⟩ := comparison
  refine ⟨a,b,c,fun h => miss ⟨_,h _ k _ (.inl rfl)⟩,fun h => p (h _ k),
    fun h => miss ⟨_,h _ k _ (.inl rfl) e⟩,?_,fun _ u m z => home m (u m z)⟩
  rintro _ u m z ⟨w,h⟩
  exact return_step universal (fun _ _ _ => trivial) m (u m z) false ⟨w,trivial,h⟩

def permanent (m : M) := ∃ x, ∀ w, m.stock x w
def bridge (k : Family) (p : M → Prop) :=
  (∃ m, k m ∧ p m) → ∀ n, k n → p n

theorem uniform (k : Family) (p : M → Prop) :
    bridge k p ↔ ∀ m n, k m → k n → (p m ↔ p n) := by
  exact ⟨fun b m n u v => ⟨fun h => b ⟨m,u,h⟩ n v,fun h => b ⟨n,v,h⟩ m u⟩,
    fun h ⟨m,u,t⟩ n v => (h m n u v).mp t⟩

theorem cost (k : Family) (h : inside k) (e : consistent k) :
    passage k ↔ ∀ m, k m → allHere m := by
  constructor
  · exact fun p m u => home m (h m u) (p m u e)
  intro a m u _
  obtain ⟨x,v⟩ := a m u
  exact ⟨false,x,v false⟩

theorem polarities (k : Family) (p : M → Prop) :
    bridge k p ↔ bridge k (fun m => ¬ p m) := by
  rw [uniform,uniform]
  constructor
  · exact fun h m n a b => not_congr (h m n a b)
  intro h m n a b
  have t := h m n a b
  exact ⟨fun u => Classical.byContradiction fun v => t.mpr v u,
    fun u => Classical.byContradiction fun v => t.mp v u⟩

theorem pair :
    permanent full ∧ ¬ permanent empty ∧
    ¬ bridge (both empty full) permanent ∧
    ¬ bridge (both empty full) (fun m => ¬ permanent m) := by
  have yes : permanent full := ⟨true,fun _ => trivial⟩
  have no : ¬ permanent empty := by
    rintro ⟨x,h⟩
    exact Bool.false_ne_true ((h false).symm.trans (h true))
  exact ⟨yes,no,fun b => no (b ⟨full,.inr rfl,yes⟩ empty (.inl rfl)),
    fun b => b ⟨empty,.inl rfl,no⟩ full (.inr rfl) yes⟩

def blank : M := ⟨full.stock,fun _ _ => False,full.inhabited⟩
theorem insufficient :
    inside (both blank full) ∧ consistent (both blank full) ∧
    (∀ m, both blank full m → permanent m) ∧
    bridge (both blank full) permanent ∧ ¬ passage (both blank full) := by
  have t : ∀ m, both blank full m → permanent m := by
    rintro _ (rfl|rfl) <;> exact pair.1
  have e : consistent (both blank full) := ⟨full,.inr rfl,sample.1⟩
  refine ⟨?_,e,t,fun _ => t,?_⟩
  · rintro _ (rfl|rfl)
    · exact fun _ _ x => x.1.elim
    exact sample.2.1
  intro p
  obtain ⟨_,x,h⟩ := p blank (.inl rfl) e
  exact h.1
end Comparison

end Philosophy.Arguments.Existence
end
