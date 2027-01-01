module

import Philosophy

namespace ContextTests
open Philosophy.Foundation
open FFL.Semantics

/- Two ways of classifying the same formula. -/
structure Point where
  value : Bool

local instance : FFL.Semantics Point (Bool → Prop) := ⟨fun p f => f p.value⟩

def on (b : Bool) := b = true
def retained : Context (Bool → Prop) := ⟨{on}, ∅⟩
def temporary : Context (Bool → Prop) := ⟨∅, {on}⟩

example : retained.premises = temporary.premises := by
  simp [retained, temporary, Context.premises]

/- The goal itself is a premise. Support alone cannot exclude circularity. -/
theorem retained_support : Context.Support Point (retained.withLocals ∅) on := by
  have h : (retained.withLocals ∅).premises = {on} := by
    simp [Context.withLocals, Context.premises, retained]
  constructor
  · rw [h]
    refine ⟨⟨true⟩, ⟨?_⟩⟩
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact (rfl : true = true)
  · rw [h]
    exact consequence_iff.mpr fun {_} hw => hw.models_set (Set.mem_singleton _)

/- Use a derived intermediate claim, then remove the premise that grounds it. -/
def offExcluded (b : Bool) := b ≠ false

theorem step (c : Context (Bool → Prop)) :
    Consequence Point (insert on c.premises) offExcluded := by
  apply consequence_iff.mpr
  intro w hw
  have h : w.value = true := hw.models_set (φ := on) (Set.mem_insert _ _)
  show w.value ≠ false
  simp [h]

example : Context.Support Point (retained.withLocals ∅) offExcluded :=
  Context.support_of_discharge retained_support.possible retained_support.follows (step _)

example : ¬ Context.Support Point (temporary.withLocals ∅) offExcluded := by
  intro support
  apply Context.not_consequence_of_countermodel (c := temporary.withLocals ∅)
    (goal := offExcluded) (⟨false⟩ : Point) _ _ support.follows
  · constructor
    simp [Context.withLocals, Context.premises, temporary]
  · exact fun h => h rfl

example : ¬ Consequence Point (temporary.withLocals ∅).premises on := by
  apply Context.not_consequence_of_countermodel (c := temporary.withLocals ∅) ⟨false⟩
  · constructor
    simp [Context.withLocals, Context.premises, temporary]
  · exact (by decide : false ≠ true)

/- An impossible context admits vacuous consequences but cannot supply support. -/
def impossible : Context (Bool → Prop) := ⟨{fun _ => False}, ∅⟩

example : Consequence Point impossible.premises on ∧
    ¬ Context.Support Point impossible on := by
  have absurdity : ∀ w : Point, ModelsSet w impossible.premises → False :=
    fun _ hw => hw.models_set (φ := fun _ => False) (Or.inl (Set.mem_singleton _))
  constructor
  · exact consequence_iff.mpr fun {w} hw => (absurdity w hw).elim
  · intro support
    obtain ⟨w, hw⟩ := support.possible
    exact absurdity w hw

end ContextTests
