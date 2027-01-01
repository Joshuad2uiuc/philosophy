module

public import Philosophy.Arguments.EssentialIndexical.Readings
public import Philosophy.Arguments.EssentialIndexical.Comparison

/-!
# Perry — The essential indexical

For an immediate motive under a strict appointment, require both personal and temporal
alignment.
-/

@[expose] public section
namespace Philosophy.Arguments.EssentialIndexical

namespace Revision

open Reconstruction Comparison

abbrev Joint := State (Bool × Bool) (Bool × Bool)
def actor (s : Joint) : View := fun w c => ∃ t n, s (w,t) (c,n)
def clock (s : Joint) : View := fun t n => ∃ w c, s (w,t) (c,n)
def depart (s : Joint) := Holds s (fun w c => w = c)

theorem coordinates (s : Joint) : depart s ↔ own (actor s) ∧ own (clock s) := by
  constructor
  · intro h
    constructor
    · rintro w c ⟨t,n,p⟩
      exact congrArg Prod.fst (h _ _ p)
    · rintro t n ⟨w,c,p⟩
      exact congrArg Prod.snd (h _ _ p)
  · rintro ⟨a,t⟩ ⟨w,i⟩ ⟨c,j⟩ h
    exact Prod.ext (a _ _ ⟨i,j,h⟩) (t _ _ ⟨w,c,h⟩)

def professor (e : View) : Joint :=
  fun w c => point false false w.1 c.1 ∧ e w.2 c.2

def schedule (bell : Bool) : View :=
  fun t n => t = true ∧ (bell = true → n = true)

theorem old (b : Bool) : named (actor (professor (schedule b))) ∧
    own (actor (professor (schedule b))) ∧ named (clock (professor (schedule b))) ∧
    professor (schedule b) (false,true) (false,true) := by
  refine ⟨⟨false,?_⟩,?_,⟨true,?_⟩,⟨rfl,rfl⟩,rfl,fun _ => rfl⟩
  · rintro _ _ ⟨_,_,p,_⟩; exact p.1
  · rintro _ _ ⟨_,_,p,_⟩; exact p.1.trans p.2.symm
  · rintro _ _ ⟨_,_,_,p⟩; exact p.1

theorem timing (e : View) : depart (professor e) ↔ own e := by
  constructor
  · intro h t n v
    exact congrArg Prod.snd (h (false,t) (false,n) ⟨⟨rfl,rfl⟩,v⟩)
  · rintro h ⟨w,t⟩ ⟨c,n⟩ ⟨p,d⟩
    exact Prod.ext (p.1.trans p.2.symm) (h t n d)

theorem response (b : Bool) : depart (professor (schedule b)) ↔ b = true := by
  rw [timing]
  constructor
  · intro h
    cases b
    · have := h true false ⟨rfl,by simp⟩; contradiction
    · rfl
  · intro e _ _ p
    exact p.1.trans (p.2 e).symm

theorem bell_only : depart (professor openName) ∧ ¬ named openName :=
  ⟨(timing _).mpr Comparison.first_person.2.2.2.1,Comparison.first_person.2.2.2.2⟩

theorem returned (s : Joint) (timely : own (clock s)) :
    depart s ↔ own (actor s) :=
  (coordinates _).trans ⟨And.left,fun a => ⟨a,timely⟩⟩

def synchronized (reverse : Bool) : Joint :=
  fun w c => w.1 = c.1 ∧ c.2 = (reverse != w.2)

theorem ranges (b : Bool) :
    (∀ w, Worlds (synchronized b) w) ∧
    (∀ c, ∃ w, synchronized b w c) ∧
    ¬ named (actor (synchronized b)) ∧ ¬ named (clock (synchronized b)) ∧
    (depart (synchronized b) ↔ b = false) := by
  have all (w : Bool × Bool) : Worlds (synchronized b) w := ⟨(w.1,b != w.2),rfl,rfl⟩
  refine ⟨all,?_,?_,?_,?_⟩
  · rintro ⟨c,n⟩
    exact ⟨(c,b != n),rfl,by cases b <;> cases n <;> rfl⟩
  · rintro ⟨a,h⟩
    obtain ⟨c,p⟩ := all (!a,false)
    have e := h (!a) c.1 ⟨false,c.2,p⟩
    cases a <;> contradiction
  · rintro ⟨a,h⟩
    obtain ⟨c,p⟩ := all (false,!a)
    have e := h (!a) c.2 ⟨false,c.1,p⟩
    cases a <;> contradiction
  · constructor
    · intro h
      cases b
      · rfl
      · have e := h (true,true) (true,false) ⟨rfl,rfl⟩
        contradiction
    · rintro rfl w c ⟨a,t⟩
      exact Prod.ext a (by simp_all)

def instant (e : View) : Joint := fun w c => e w.1 c.1 ∧ w.2 = c.2

theorem shopper (e : View) : depart (instant e) ↔ own e := by
  constructor
  · intro h w c p
    exact congrArg Prod.fst (h (w,false) (c,false) ⟨p,rfl⟩)
  · intro h w c p
    exact Prod.ext (h _ _ p.1) p.2

end Revision

end Philosophy.Arguments.EssentialIndexical
end
