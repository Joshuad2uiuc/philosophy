module

public import Philosophy.Arguments.Existence.Readings
public import Philosophy.Arguments.Existence.Comparison

/-!
# Kant — Existence and the ontological proof

Retain qualitative marks and require separate grounds to convert the conditional.
-/

@[expose] public section
namespace Philosophy.Arguments.Existence

namespace Revision
open Comparison

def stays (m : M) (x : Bool) := ∀ w, m.stock x w
def forward (m : M) := ∀ x, stays m x → ∀ w, m.concept x w
def existsOne (m : M) := permanent m ∧ forward m
def uniqueAt (m : M) (w : Bool) := ∀ x y, named m x w → named m y w → x = y
def even (m : M) (w : Bool) :=
  ∀ x y, named m x w → named m y w → stays m x → stays m y
def infers (r : Rule) (e : M → Prop) :=
  ∀ k, r k → ∀ m, k m → existsOne m → e m → divine m
def each (m : M) := ∀ w, uniqueAt m w
def here (m : M) := uniqueAt m false
def late : M := ⟨fun x w => x = false ∨ w = true,fun _ _ => True,
                   fun _ => ⟨false,.inl rfl⟩⟩
def sole : M := ⟨fun x _ => x = false,fun x _ => x = false,fun _ => ⟨false,rfl⟩⟩

theorem particular (m : M) (h : existsOne m) : allHere m := by
  obtain ⟨⟨x,a⟩,b⟩ := h
  exact ⟨x,fun w => ⟨b _ a w,a w⟩⟩
theorem agreement (m : M) (h : existsOne m) :
    divine m ↔ ∀ w, even m w := by
  refine ⟨fun k w _ y _ t _ v => (k w y t v trivial).2,?_⟩
  obtain ⟨x,f⟩ := particular m h
  intro e w y a v _
  have z := e w x y (f w) a (fun u => (f u).2)
  exact ⟨h.2 y z v,z v⟩
theorem witness : marks (single late) ∧ existsOne late ∧ here late ∧
    ¬ divine late ∧ ¬ each late ∧ allHere late := by
  have h : existsOne late := ⟨⟨false,fun _ => .inl rfl⟩,fun _ _ _ => trivial⟩
  have a : named late true true := ⟨trivial,.inr rfl⟩
  have n : ¬divine late := fun d => by
    have z := (d true true a false trivial).2
    exact z.elim (Ne.symm Bool.false_ne_true) Bool.false_ne_true
  refine ⟨?_,h,?_,n,fun e => Bool.false_ne_true
    (e true false true ⟨trivial,.inl rfl⟩ a),particular late h⟩
  · rintro _ rfl _ _ _ _ _
    trivial
  intro x y u v
  exact (u.2.resolve_right Bool.false_ne_true).trans (v.2.resolve_right Bool.false_ne_true).symm

theorem cases_fit :
    marks (single sole) ∧ inside (single sole) ∧ existsOne sole ∧ each sole := by
  refine ⟨?_,?_,?_,fun _ _ _ a b => a.1.trans b.1.symm⟩
  · rintro _ rfl _ _ h _ _
    exact h.1
  · rintro _ rfl _ _ h _ _
    exact h
  exact ⟨⟨false,fun _ => rfl⟩,fun _ h => h⟩

theorem inherited :
    infers inside each ∧ infers inside here ∧ infers marks each ∧ ¬ infers marks here := by
  obtain ⟨a,b,c,d,_⟩ := witness
  refine ⟨fun _ h m t _ _ => h m t,fun _ h m t _ _ => h m t,?_,
    fun t => d (t _ a _ rfl b c)⟩
  intro _ _ m _ h e
  exact (agreement _ h).mpr (fun w x y t u g => e w x y t u ▸ g)

theorem cheaper :
    existsOne full ∧ (∀ w, even full w) ∧ ¬here full :=
  ⟨⟨pair.1,fun _ _ _ => trivial⟩,fun _ _ _ _ _ _ _ => trivial,
   fun e => Bool.false_ne_true (e _ _ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩)⟩

def priority (e : M → Prop) := ∀ m, existsOne m → e m → ∀ w, even m w
theorem license : priority each ∧ ¬priority here := by
  obtain ⟨_,b,c,d,_⟩ := witness
  exact ⟨fun _ _ e w x y t u g => e w x y t u ▸ g,
    fun h => d ((agreement _ b).mpr (h late b c))⟩

def moving : M := ⟨rotate,fun _ _ => True,empty.inhabited⟩
theorem rotates : marks (single moving) ∧ forward moving ∧ each moving ∧
    (∀ w, even moving w) ∧ (∀ w, instanceAt moving w) ∧ ¬ permanent moving ∧
    ¬allHere moving ∧ ¬ divine moving := by
  have n : ¬ permanent moving := pair.2.1
  have a : ∀ w, instanceAt moving w := fun w => ⟨w,trivial,rfl⟩
  have b : ¬ allHere moving := fun ⟨x,z⟩ => n ⟨x,fun w => (z w).2⟩
  refine ⟨?_,fun _ _ _ => trivial,?_,fun _ x _ _ _ t => (n ⟨x,t⟩).elim,a,n,b,
    fun h => b (home moving h ⟨false,a false⟩)⟩
  · rintro _ rfl _ _ _ _ _
    trivial
  intro _ _ _ u v
  exact u.2.trans v.2.symm

theorem return_panel :
    ¬ triangle ∧ kept ∧ ¬ sum ∧ ¬ bare marks ∧ ¬ possible marks ∧ ¬ leibniz marks ∧
    ¬ within marks ∧ ¬ common marks := second

theorem old_scope (k : Family) (a : ∀ m, k m → existsOne m) :
    inside k ↔ ∀ m, k m → ∀ w, even m w :=
  ⟨fun t m h => (agreement m (a m h)).mp (t m h),
   fun t m h => (agreement m (a m h)).mpr (t m h)⟩

end Revision

end Philosophy.Arguments.Existence
end
