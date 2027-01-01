module

public import Philosophy.Arguments.TestimonialInjustice.Reconstruction

/-!
# Fricker — Testimonial injustice

When is the evidence sufficient for an identity-prejudicial testimonial injustice against this
speaker?
-/

@[expose] public section
namespace Philosophy.Arguments.TestimonialInjustice

namespace Comparison
open Reconstruction
structure Hearing where
  grade : Episode
  prejudice : Bool := true
  cost : Bool := false
  duty : Bool := false
  -- Above this grade the role forecloses individual contribution.
  limit : Option Nat := none

def low (h : Hearing) := h.prejudice &&
  decide (h.grade.actual < h.grade.repaired ∧ h.grade.actual < h.grade.due)
def high (h : Hearing) := h.prejudice &&
  decide (h.grade.repaired < h.grade.actual ∧ h.grade.due < h.grade.actual)
def symmetric (h : Hearing) := low h || high h

def mild : Hearing := {grade:=⟨2,3,3,3⟩}
def reject : Hearing := {grade:=⟨1,3,3,3⟩}
def weak : Hearing := {grade:=⟨1,1,1,1⟩}
def praise : Hearing := {grade:=⟨3,2,2,2⟩}
def burden := {praise with cost:=true}
def token := {praise with limit:=some 2}
def unrelated : Hearing := {grade:=⟨2,2,3,3⟩}
def tests (r : Hearing → Bool) :=
  [[mild],[reject],[weak],[praise],[burden],[token],[praise,mild],[unrelated]].map
    fun statements => statements.any r

theorem deficits : tests low =
    [true,true,false,false,false,false,true,false] := by decide
theorem all_changes : tests symmetric =
    [true,true,false,true,true,true,true,false] := by decide

def choice (h : Hearing) (n : Nat) :=
  !h.duty && h.limit.all fun k => decide (n ≤ k)
def displaced (h : Hearing) :=
  choice h h.grade.due && choice h h.grade.repaired && !choice h h.grade.actual
def rights (h : Hearing) := low h || (h.prejudice && displaced h)
theorem role : tests rights =
    [true,true,false,false,false,true,true,false] := by decide

def stand (h : Hearing) (n : Nat) : Option Nat → Prop
  | none => choice h n = true
  | some a => degree n a
theorem two_losses (h : Hearing) :
    Withheld (stand h) h.grade ↔
      Withheld degree h.grade ∨ displaced h = true := by
  constructor
  · rintro ⟨_|t,d,r,a⟩
    · right; simp [stand] at d r a; simp [displaced,d,r,a]
    · exact .inl ⟨t,d,r,a⟩
  · rintro (⟨t,d,r,a⟩|k)
    · exact ⟨some t,d,r,a⟩
    · simp [displaced] at k
      exact ⟨none,k.1.1,k.1.2,by simp [stand,k.2]⟩

theorem extended (h : Hearing) :
    rights h = true ↔ h.prejudice = true ∧ Withheld (stand h) h.grade := by
  rw [two_losses,(recognition_iff degree).mpr full_standing]
  simp [rights,low,Deficit,LocalDrop]
  grind

theorem boundary (h : Hearing) :
    displaced h = true ↔ h.duty = false ∧
      ∃ k, h.limit = some k ∧ max h.grade.due h.grade.repaired ≤ k ∧ k < h.grade.actual := by
  cases h with
  | mk g p c d k =>
    cases d <;> cases k <;> simp [displaced,choice] <;> omega

theorem only_excess (h : Hearing) :
    rights h = true → symmetric h = true := by
  simp only [rights,symmetric,low,high,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,boundary]
  rintro (d|⟨p,_,k,_,a,b⟩)
  · exact .inl d
  · exact .inr ⟨p,by omega,by omega⟩

theorem not_nested (k : Nat) (h : Hearing) (l : h.limit = some k) (d : h.duty = false) :
    ¬ Nested (stand h) := by
  intro mono
  have := mono k (k+1) (by omega) none (by simp [stand,choice,l,d])
  simp [stand,choice,l,d] at this; omega

def doctor := {praise with cost:=true,duty:=true}
theorem same_restriction :
    doctor.grade = token.grade ∧ high doctor = true ∧ high token = true ∧
    choice doctor doctor.grade.actual = false ∧ choice token token.grade.actual = false ∧
    choice doctor doctor.grade.repaired = false ∧ choice token token.grade.repaired = true ∧
    rights doctor = false ∧ rights token = true := by exact ⟨rfl,by decide⟩
theorem score_only :
    ¬∃ judge : Episode → Bool, ∀ h, judge h.grade = rights h := by
  rintro ⟨judge,f⟩
  have t := f token; have d := f doctor
  rw [same_restriction.1] at d
  exact Bool.noConfusion (show false = true from d.symm.trans t)

theorem confounded :
    let both := {token with duty:=true}
    high both = true ∧ rights both = false ∧
    rights {both with duty:=false} = true := by decide

theorem totals :
    praise.grade.actual + mild.grade.actual = praise.grade.due + mild.grade.due ∧
    praise.grade.actual + mild.grade.actual = praise.grade.repaired + mild.grade.repaired ∧
    2 ≤ mild.grade.actual ∧ 2 ≤ praise.grade.actual ∧
    low mild = true ∧ low praise = false := by decide

theorem ethical (h : Hearing) (G W : Episode → Prop)
    (respect : Respect (stand h) G W) (idBad : G h.grade) (result : rights h = true) :
    W h.grade := by
  obtain ⟨a,d,r,u⟩ := ((extended h).mp result).2
  exact respect _ a idBad d u r
end Comparison

end Philosophy.Arguments.TestimonialInjustice
end
