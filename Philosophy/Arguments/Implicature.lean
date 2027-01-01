module

public import Philosophy.Arguments.Implicature.Readings
public import Philosophy.Arguments.Implicature.Comparison

/-!
# Grice — Conversational implicature

A suggestion relevant only as a source of petrol requires a live joint possibility. Evidence
from omission depends separately on what detail was requested.
-/

@[expose] public section
namespace Philosophy.Arguments.Implicature

namespace Revision
open Comparison

open Reconstruction Reading
def projected (e : State) : State := fun x => ∃ y, e y ∧ x = (y.1 && y.2, y.2)
def canBuy (q : State → Prop) := ∀ e, q e → e (true,true)
def sure (q : State → Prop) := ∀ e, q e → K e address
def split : State := fun x => x = (true,false) ∨ x = (false,true)
def detail (e : State) := Reply literal trip True e
def goal (e : State) := Reply finalOnly trip True (projected e)

theorem divided : detail split ∧ ¬canBuy detail ∧ ¬sure detail := by
  have d : detail split := by
    refine ⟨⟨_,.inl rfl⟩,fun _ _ => trivial,by simp [trip],?_⟩
    rintro _ _ (⟨_,n⟩|⟨h,_⟩)
    · obtain ⟨_,h⟩ := show Named split from n
      have e := (h _ (.inl rfl)).trans (h _ (.inr rfl)).symm
      contradiction
    · contradiction
  exact ⟨d,fun h => by have a := h _ d; simp [split] at a,
    fun h => by have a := h _ d _ (.inl rfl); simp [address] at a⟩

theorem open_case : goal region ∧ ¬sure goal := by
  have r : goal region := by
    refine ⟨⟨_,(true,true),trivial,rfl⟩,fun _ _ => trivial,by simp [trip],?_⟩
    rintro _ _ (⟨_,n⟩|⟨h,_⟩)
    · obtain ⟨b,h⟩ := show Advice (projected region) from n
      have z := h _ ⟨(true,true),trivial,rfl⟩
      have k := h _ ⟨(true,false),trivial,rfl⟩
      exact Bool.noConfusion (z.trans k.symm)
    · contradiction
  exact ⟨r,fun f => by have a := f _ r (true,false) trivial; simp [address] at a⟩

theorem uncertain : canBuy goal ∧ ¬goal address := by
  have h := (advice finalOnly).mpr (by decide)
  constructor
  · intro e p
    apply Classical.byContradiction
    intro n
    apply h _ p
    refine ⟨false,?_⟩
    rintro _ ⟨⟨(_|_),(_|_)⟩,m,rfl⟩ <;> first | rfl | exact False.elim (n m)
  · intro p
    apply h _ p
    refine ⟨true,?_⟩
    rintro _ ⟨y,k,rfl⟩
    rw [show y = (true,true) from k]
    rfl

-- No targeted request for more than the lead itself.
def suggest (c : Context) (e : State) :=
  Reply helpful c True e ∧ ∃ y, e y ∧ near y ∧ east y

theorem leads (c : Context) (s : c.signal = false) :
    canBuy (suggest c) ∧ ¬sure (suggest c) ∧ suggest c region := by
  have pos : suggest c region := ⟨supported _ _ s, (true,true),trivial,rfl,rfl⟩
  refine ⟨?_,fun h => ?_,pos⟩
  · rintro e ⟨_,⟨a,b⟩,h,v,w⟩
    change a = true at v
    change b = true at w
    subst a; subst b
    exact h
  · have bad := h _ pos (true,false) trivial
    simp [address] at bad

theorem known : suggest country address ∧ ¬goal address :=
  ⟨⟨(compatible _ _).2 (.inl ⟨by simp [need,country],rfl⟩),(true,true),rfl,rfl,rfl⟩,
    uncertain.2⟩

def emptyTank : State := fun x => x = (true,false)
theorem blocked :
    Reply finalOnly broken True (projected emptyTank) ∧
    Reply helpful broken True emptyTank ∧ ¬suggest broken emptyTank ∧
    suggest broken address := by
  refine ⟨⟨⟨_,(true,false),rfl,rfl⟩,fun _ _ => trivial,by simp [broken],by simp [broken]⟩,
    ⟨⟨_,rfl⟩,fun _ _ => trivial,by simp [broken],by simp [broken]⟩,
    fun f => ?_,⟨(compatible _ _).2 (.inr rfl),(true,true),rfl,rfl,rfl⟩⟩
  have bad := (leads broken rfl).1 _ f
  simp [emptyTank] at bad

def respond (lead : Bool) (m : Reading) (c : Context) (w : Prop) (e : State) :=
  Reply m c w e ∧ (lead = true → ∃ y, e y ∧ near y ∧ east y)
theorem continuity (m : Reading) (c : Context) (w : Prop) (e : State) :
    (respond false m c w e ↔ Reply m c w e) ∧
    (respond true helpful c True e ↔ suggest c e) := by
  simp [respond,suggest]

theorem return_case (m : Reading) :
    (∀ e, respond false m trip True e → ¬Named e) ∧
    (∀ w e, Named e → respond false m trip w e → ¬w) :=
  ⟨fun e h => town m e h.1, fun w e n h => (motive m).1 w e n h.1⟩

theorem lead_alone (m : Reading) :
    ¬canBuy (Reply m country True) ∧ ¬sure (Reply m country True) := by
  have p : Reply m country True split :=
    ⟨⟨_,.inl rfl⟩,fun _ _ => trivial,by simp [country],by simp [due,need,country]⟩
  exact ⟨fun h => by have a := h _ p; simp [split] at a,
    fun h => by have a := h _ p _ (.inl rfl); simp [address] at a⟩

end Revision

end Philosophy.Arguments.Implicature
end
