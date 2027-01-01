module

public import Philosophy.Arguments.ProblemOfEvil.Readings
public import Philosophy.Arguments.ProblemOfEvil.Comparison

/-!
# Mackie and Walton — The logical problem of evil

Apply adequate replacement to the sufferer’s eligible benefit. Distinguish doing this person
good with consent from averting a greater injury to this person.
-/

@[expose] public section
namespace Philosophy.Arguments.ProblemOfEvil

namespace Revision
open Comparison Comparison.View

structure Transfer where
  oldRank : Nat
  alternativeHarm : Nat
  newRank : Nat
  oldForSelf : Bool
  newForSelf : Bool
  consents : Bool

def plain (t : Transfer) := test t.oldRank t.alternativeHarm t.newRank
def personal (t : Transfer) := test
  (if t.consents && t.oldForSelf then t.oldRank else 0)
  t.alternativeHarm (if t.newForSelf then t.newRank else 0)

def other : Transfer := ⟨8,0,8,false,false,true⟩
def sufferer : Transfer := ⟨8,0,8,true,false,true⟩
theorem adequate :
    prevents sufficient (plain other) ∧ prevents sufficient (plain sufferer) ∧
    live sufficient (plain other) ∧ live sufficient (plain sufferer) := by
  have h := revise sufficient 8 0 8 (.inr rfl)
  have a := h.2.mpr (by decide)
  exact ⟨a,a,h.1,h.1⟩

theorem demanding :
    ¬prevents strict (plain other) ∧ ¬prevents strict (plain sufferer) ∧
    defensible strict (plain other) false ∧ defensible strict (plain sufferer) false := by
  have b := (equality 8 0 8).mpr (by decide)
  have a : defensible strict (test 8 0 8) false := by
    simp [defensible,option,test,admissible]
  exact ⟨b.2,b.2,a,a⟩

theorem boundary (t : Transfer) :
    live sufficient (personal t) ∧
    (prevents sufficient (personal t) ↔
      t.alternativeHarm < 5 ∧
      (t.consents = false ∨ t.oldForSelf = false ∨ t.oldRank ≤ 5 ∨
        (t.newForSelf = true ∧ t.oldRank ≤ t.newRank))) := by
  refine ⟨(revise _ _ _ _ (.inr rfl)).1,?_⟩
  unfold personal
  rw [(revise sufficient _ _ _ (.inr rfl)).2]
  cases t with
  | mk g h d a b c => cases a <;> cases b <;> cases c <;> simp <;> omega

theorem different :
    prevents sufficient (personal other) ∧ ¬prevents sufficient (personal sufferer) ∧
    defensible sufficient (personal sufferer) false ∧
    defensible sufficient (personal other) true ∧
    defensible sufficient (personal sufferer) true := by
  refine ⟨(boundary other).2.mpr (by decide),
    fun p => absurd ((boundary sufferer).2.mp p) (by decide),?_⟩
  simp [defensible,admissible,option,personal,test,other,sufferer]

theorem obstruction :
    ¬∃ judge : Menu → Prop,
       ∀ t, judge (plain t) ↔ prevents sufficient (personal t) := by
  rintro ⟨judge,k⟩
  exact different.2.1 ((k sufferer).mp ((k other).mpr different.1))

theorem original (g h d : Nat) (v : View) :
    let t := Transfer.mk g h d true true true
    (prevents v (personal t) ↔ prevents v (test g h d)) ∧
    (covers v (personal t) ↔ covers v (test g h d)) ∧
    (∀ b, defensible v (personal t) b ↔ defensible v (test g h d) b) :=
  ⟨Iff.rfl,Iff.rfl,fun _ => Iff.rfl⟩

theorem walton :
    covers sufficient (personal other) ∧ ¬ covers sufficient (personal sufferer) ∧
    (∀ b, defensible sufficient (personal other) b → Reconstruction.Walton.p13 (narrow b)) ∧
    (defensible sufficient (personal sufferer) false ∧
      Reconstruction.Walton.p08 (narrow false) ∧ Reconstruction.Walton.p10 (narrow false) ∧
      Reconstruction.Walton.p12 (narrow false) ∧ ¬Reconstruction.Walton.p07 (narrow false)) := by
  have h := (restricted _ _).1.mpr different.1
  obtain ⟨p,q,r,u,_⟩ := receiver false
  exact ⟨h,fun s => different.2.1 ((restricted _ _).1.mp s),
    (restricted _ _).2.mp h,different.2.2.1,p,q,r,fun s => Bool.noConfusion (u.mp s)⟩

theorem tests :
    prevents sufficient (personal {sufferer with consents:=false}) ∧
    prevents sufficient (personal {sufferer with newForSelf:=true}) ∧
    (∀ d, ¬prevents sufficient (personal {sufferer with newRank:=d})) ∧
    ¬prevents sufficient (personal {other with alternativeHarm:=6}) := by
  simp only [(boundary _).2,other,sufferer]
  simp

-- A preventive benefit is indexed by the further harm to this sufferer
-- which only the harmful intervention can avert.
def prevention (t : Transfer) (averts : Bool) :=
  personal {t with consents:= t.consents || averts}
def involuntary := {sufferer with consents:=false}
theorem nonconsent (g : Nat) :
    let s := {involuntary with oldRank:=g}
    prevents sufficient (prevention s false) ∧
    (prevents sufficient (prevention s true) ↔ g ≤ 5) ∧
    (5 < g → defensible sufficient (prevention s true) false) ∧
    prevents sufficient (prevention {s with oldForSelf:=false} true) := by
  simp only [prevention, (boundary _).2]
  simp [involuntary, sufferer,defensible,admissible,option,personal,test]
  omega

theorem greater_harm :
    prevents sufficient (prevention involuntary false) ∧
    ¬prevents sufficient (prevention involuntary true) ∧
    defensible sufficient (prevention involuntary true) false := by
  have h := nonconsent 8
  exact ⟨h.1,fun p => absurd (h.2.1.mp p) (by decide),h.2.2.1 (by decide)⟩
end Revision

end Philosophy.Arguments.ProblemOfEvil
end
