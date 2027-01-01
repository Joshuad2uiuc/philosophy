module

public import Philosophy.Arguments.Mary.Readings
public import Philosophy.Arguments.Mary.Comparison

/-!
# Jackson — Mary’s room

Keep full mastery and test coverage by a coextensive entry with the same bearer and property.
-/

@[expose] public section
namespace Philosophy.Arguments.Mary

namespace Revision

open Reconstruction Comparison

abbrev Peter := classOnly identityView

theorem old :
    allKnown Peter ∧ learned Peter ∧ reject false false Peter ∧ ¬ reject false true Peter :=
  ⟨(same_underlying false).1,(same_underlying false).2.1,
    (same_underlying false).2.2.2⟩

structure Entry where
  bearer : Nat
  quality : Nat
  wording : Claim

def represents (c : Course) (x y : Entry) :=
  x.bearer = y.bearer ∧ x.quality = y.quality ∧
  SameFact c.possible x.wording y.wording

def omitted (c : Course) (book : Entry → Prop) (target : Entry) :=
  learned c ∧ ¬∃ e, book e ∧ represents c e target

def record (i j : Nat) : Entry := ⟨i,j,dossier⟩
def impression : Entry := ⟨0,0,targetRed⟩
def only (e : Entry) (d : Entry) := d = e

theorem realization (i j : Nat) :
    (∀ q, Peter.theory q ↔ ∃ e, only (record i j) e ∧ e.wording = q) ∧
    (omitted Peter (only (record i j)) impression ↔ ¬(i = 0 ∧ j = 0)) := by
  constructor
  · intro q
    change q = dossier ↔ _
    simp [only,record,eq_comm]
  · have p : SameFact Peter.possible dossier targetRed := old_fact_new_way.2.2.1
    have h := old.2.1
    simp [omitted,h,only,represents,record,impression,p]

theorem tests :
    omitted Peter (only (record 0 1)) impression ∧
    ¬ omitted Peter (only (record 0 0)) impression ∧
    omitted Peter (only (record 1 0)) impression :=
  ⟨(realization _ _).2.mpr (by decide),fun h => (realization _ _).2.mp h (by decide),
    (realization _ _).2.mpr (by decide)⟩

theorem retained (c : Course) (book : Entry → Prop)
    (inside : ∀ e, book e → c.theory e.wording) (h : reject false true c) :
    omitted c book impression := by
  refine ⟨h.1,?_⟩
  rintro ⟨e,m,r⟩
  exact h.2 ⟨e.wording,inside e m,r.2.2⟩

theorem original (book : Entry → Prop)
    (inside : ∀ e, book e → (classOnly matched).theory e.wording) :
    omitted (classOnly matched) book impression :=
  retained _ _ inside (full false true _ complete_history.1 complete_history.2)

def listOf (key : Bool → Nat) (e : Entry) := ∃ i, e = record 0 (key i)
def occupies (key : Bool → Nat) (i : Bool) :=
  represents Peter (record 0 (key i)) impression

theorem book (key : Bool → Nat) :
    (∀ q, Peter.theory q ↔ ∃ e, listOf key e ∧ e.wording = q) ∧
    (omitted Peter (listOf key) impression ↔ ∀ i, key i ≠ 0) := by
  constructor
  · intro q
    constructor
    · intro h
      exact ⟨_,⟨false,rfl⟩, Eq.symm (show q = dossier from h)⟩
    · rintro ⟨_,⟨_,rfl⟩,rfl⟩
      rfl
  · constructor
    · intro h i e
      exact h.2 ⟨_,⟨i,rfl⟩,rfl,e,old_fact_new_way.2.2.1⟩
    · intro n
      refine ⟨old.2.1,?_⟩
      rintro ⟨_,⟨i,rfl⟩,k⟩
      exact n i k.2.1

def paired (x i : Bool) := if i = x then 0 else 1

theorem witness_scope :
    (∀ x, ¬omitted Peter (listOf (paired x)) impression) ∧
    ¬(∃ i, ∀ x, occupies (paired x) i) ∧
    omitted Peter (listOf (fun _ => 1)) impression := by
  refine ⟨fun x h => (book _).2.mp h x (by simp [paired]),?_,
    (book _).2.mpr (fun _ => by decide)⟩
  rintro ⟨i,h⟩
  have k : paired (!i) i = 0 := (h (!i)).2.1
  cases i <;> simp [paired] at k

end Revision

end Philosophy.Arguments.Mary
end
