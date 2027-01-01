module

public import Philosophy.Arguments.SeaBattle.Readings
public import Philosophy.Arguments.SeaBattle.Comparison

/-!
# Aristotle — Tomorrow’s sea battle

Drop the direct inference from lack of a positive truth verdict to a demand for withdrawal.
-/

@[expose] public section
namespace Philosophy.Arguments.SeaBattle

namespace Revision

open Reconstruction Comparison Comparison.Rule

def voyage : Hx := (true,true)
def negative (r : Rule) (_shown : Bool) :=
  ¬ read record 1 1 Prod.snd r voyage true

theorem both (b : Bool) : negative assess b := by
  intro h
  exact (open_iff _ _ _ _).mp (Comparison.staged true).2.2.1
    (Or.inl h)

theorem neither (b : Bool) : ¬ negative course b := fun n => n rfl

-- The worry about sailing supplies no live witness. The argument for
-- openness displays every course that was possible at time 1.
def exhibits (showAll : Bool) (k : Hx) :=
  showAll = true ∧ Together record 1 voyage k

def support (a : Nat) (log sight : Bool) :=
  (log = true ∧ Settled record a voyage Prod.fst true) ∨
  (sight = true ∧ Settled record a voyage Prod.snd true)

def withdraw (a : Nat) (shown log sight : Bool) :=
  ¬ support a log sight ∨ ∃ k, exhibits shown k ∧
    Together record a voyage k ∧ k.2 = false

theorem comparison (shown : Bool) :
    withdraw 1 shown true false ↔ shown = true := by
  constructor
  · rintro (no|⟨k,⟨h,_⟩,_⟩)
    · exact (no (.inl ⟨rfl,fun k h => (h 1 (by decide)).symm⟩)).elim
    · exact h
  · intro e
    obtain ⟨k,h,n⟩ := (Comparison.staged true).2.2.1.2
    exact .inr ⟨k,⟨e,h⟩,h,n⟩

theorem after (shown : Bool) :
    ¬ withdraw 2 shown false true ∧
    read record 1 2 Prod.snd assess voyage true ∧
    ¬ Settled record 1 voyage Prod.snd true := by
  have now := (Comparison.staged true).2.2.2.1
  have old := Comparison.later_battle record 1 2 voyage Prod.snd (by decide)
    (Comparison.staged true).2.2.1 now assess
  refine ⟨?_,old.1.mpr (by intro h; cases h),old.2.2⟩
  rintro (n|⟨k,_,h,e⟩)
  · exact n (.inr ⟨rfl,now⟩)
  · exact Bool.false_ne_true (e.symm.trans (now k h))

def duty (a : Nat) (live proper shown log sight : Bool) :=
  live = true ∧ proper = true ∧ withdraw a shown log sight

theorem activation (a : Nat) (shown log sight : Bool) :
    ¬ duty a false true shown log sight ∧ ¬ duty a true false shown log sight :=
  ⟨fun h => Bool.false_ne_true h.1,fun h => Bool.false_ne_true h.2.1⟩

theorem lack (shown : Bool) :
    duty 2 true true shown false false ∧ ¬ duty 2 true true shown false true := by
  exact ⟨⟨rfl,rfl,.inl (by simp [support])⟩,fun h => (after shown).1 h.2.2⟩

theorem retest (shown : Bool) :
    duty 1 true true shown true false ↔ shown = true := by
  simp [duty,comparison]

def triggered (live proper : Bool) (failure : Prop) :=
  live = true ∧ proper = true ∧ failure

theorem calm :
    ¬ Comparison.read record 1 2 Prod.snd assess (true,false) true ∧
    ∀ failure, ¬ triggered true false failure :=
  ⟨Comparison.later_calm _ _ _ _ _ (Comparison.staged false).2.2.2.1 assess,
   fun _ h => Bool.false_ne_true h.2.1⟩

end Revision

end Philosophy.Arguments.SeaBattle
end
