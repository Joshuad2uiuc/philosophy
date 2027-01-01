module

public import Philosophy.Arguments.SubstanceMonism.Readings
public import Philosophy.Arguments.SubstanceMonism.Comparison

/-!
# Spinoza — Substance monism

Identifying a bearer affirmatively for this inquirer requires that one mind can use the
identifying marks together. A nonempty description also requires some accessible mark of that
bearer.
-/

@[expose] public section
namespace Philosophy.Arguments.SubstanceMonism

namespace Revision
open Comparison

open Reconstruction Letter
variable {W S A : Type} (m : Account W S A) (w : W) (x : S)
def identifiesBy (d : A → Prop) :=
  (∀ a, d a → m.has x a) ∧ ∀ y, m.sub w y → (∀ a, d a → m.has y a) → x = y

def localMark :=
  ∃ a, m.has x a ∧ ∀ y, m.sub w y → m.has y a → x = y

def accessible (canUse : A → Prop) :=
  ∃ d : A → Prop, (∀ a, d a → canUse a) ∧ identifiesBy m w x d

theorem boundary (canUse : A → Prop) :
    accessible m w x canUse ↔
      ∀ y, m.sub w y → (∀ a, canUse a → m.has x a → m.has y a) → x = y := by
  constructor
  · rintro ⟨d,v,t,k⟩ y hy h
    exact k y hy (fun a ha => h a (v a ha) (t a ha))
  · intro h
    exact ⟨fun a => canUse a ∧ m.has x a,fun _ ha => ha.1,fun _ ha => ha.2,
      fun y hy hold => h y hy (fun a v t => hold a ⟨v,t⟩)⟩

theorem same_descriptions :
    (∀ z u, m.sub z u → accessible m z u (fun _ => True)) ↔ describes m := by
  constructor
  · intro h z u a; obtain ⟨d,_,k⟩ := h z u a; exact ⟨d,k⟩
  · intro h z u a; obtain ⟨d,t,k⟩ := h z u a; exact ⟨d,fun _ _ => trivial,t,k⟩

theorem price :
    (∀ z u, m.sub z u → accessible m z u (fun _ => True)) ↔ affirmative m :=
  (same_descriptions m).trans exact_price

theorem preserves (g : S) (full : Absolute m g) (necessary : Necessary m g)
    (real : Realizable m) (canUse : A → Prop)
    (names : ∀ z u, m.sub z u → accessible m z u canUse) :
    P14 m g w := by
  apply sufficient _ full necessary real
  intro z u v hu hv h
  exact (boundary m z u canUse).mp (names z u hu) v hv (fun a _ => h a)

def visible (a : Letter) := a ≠ e
theorem unlimited : accessible circle () e (fun _ => True) ∧
    accessible circle () d (fun _ => True) :=
  have h := (same_descriptions circle).mpr joint.1
  ⟨h () e trivial,h () d trivial⟩

theorem no_private (x : Letter) : ¬ localMark circle () x := by
  rintro ⟨a,t,h⟩
  cases a
  · exact Letter.noConfusion ((h d trivial (by simp [circle])).symm.trans
      (h e trivial (by simp [circle])))
  · exact Letter.noConfusion ((h c trivial (by simp [circle])).symm.trans
      (h e trivial (by simp [circle])))
  · exact Letter.noConfusion ((h c trivial (by simp [circle])).symm.trans
      (h d trivial (by simp [circle])))

theorem two_marks :
    accessible circle () e visible ∧ ¬ accessible circle () d visible ∧
    ¬ accessible circle () c visible := by
  constructor
  · apply (boundary ..).mpr
    intro y _ h
    cases y
    · exact (h c (by simp [visible]) (by simp [circle]) rfl).elim
    · exact (h d (by simp [visible]) (by simp [circle]) rfl).elim
    · rfl
  · constructor <;> intro a <;>
      exact Letter.noConfusion ((boundary ..).mp a e trivial (fun i v _ => Ne.symm v))

def substantive (canUse : A → Prop) :=
  ∃ d : A → Prop, (∃ a, d a) ∧ (∀ a, d a → canUse a) ∧ identifiesBy m w x d

theorem nonempty (canUse : A → Prop) :
    substantive m w x canUse ↔
      accessible m w x canUse ∧ ∃ a, canUse a ∧ m.has x a := by
  constructor
  · rintro ⟨d,⟨a,ha⟩,v,t,h⟩
    exact ⟨⟨d,v,t,h⟩,a,v a ha,t a ha⟩
  · rintro ⟨q,a,ha⟩
    exact ⟨fun i => canUse i ∧ m.has x i,⟨a,ha⟩,fun _ h => h.1,fun _ h => h.2,
      fun y hy t => (boundary ..).mp q y hy (fun i v k => t i ⟨v,k⟩)⟩

theorem full_price :
    (∀ z u, m.sub z u → substantive m z u (fun _ => True)) ↔
      affirmative m ∧ Expressed m := by
  constructor
  · intro h
    refine ⟨(price m).mp (fun z u t => ((nonempty ..).mp (h z u t)).1),?_⟩
    intro z u t
    obtain ⟨a,_,v⟩ := ((nonempty ..).mp (h z u t)).2
    exact ⟨a,v⟩
  · rintro ⟨p,t⟩ z u h
    obtain ⟨a,v⟩ := t z u h
    exact (nonempty ..).mpr ⟨(price m).mpr p z u h,a,trivial,v⟩

def sole : Account Unit Unit Letter := ⟨fun _ _ => True,fun _ _ => False,fun _ => True⟩
theorem empty_works :
    affirmative sole ∧ accessible sole () () (fun _ => False) ∧
    ¬ substantive sole () () (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ _ => rfl,(boundary ..).mpr (fun _ _ _ => rfl),?_⟩
  rw [nonempty]
  simp [sole]

def sight (i a : Letter) := a = i
theorem separate :
    (∀ a, ∃ i, sight i a) ∧
    (∀ i, ¬ accessible circle () e (sight i)) ∧
    substantive circle () e (fun a => ∃ i, sight i a) ∧
    substantive circle () e visible ∧ ¬ substantive circle () d visible := by
  refine ⟨fun a => ⟨a,rfl⟩,?_,?_,?_,fun h => two_marks.2.1 ((nonempty ..).mp h).1⟩
  · intro i h
    have k := (boundary ..).mp h
    cases i
    · exact Letter.noConfusion (k d trivial (by simp [sight,circle]))
    · exact Letter.noConfusion (k c trivial (by simp [sight,circle]))
    · exact Letter.noConfusion (k c trivial (by simp [sight,circle]))
  · apply (nonempty ..).mpr
    exact ⟨(boundary ..).mpr (fun y hy h => (boundary ..).mp unlimited.1 y hy
      (fun a _ => h a ⟨a,rfl⟩)),c,⟨c,rfl⟩,by simp [circle]⟩
  · exact (nonempty ..).mpr ⟨two_marks.1,c,by simp [visible],by simp [circle]⟩

end Revision

end Philosophy.Arguments.SubstanceMonism
end
