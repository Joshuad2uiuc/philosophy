module

import Philosophy.Logic.Studies.Truth

namespace Tests.StudyTruth
open Philosophy.Logic.Bilateral
open Philosophy.Logic.Studies.Truth
open Sentences Name

/-- The two sentences agree in the least fixed point but can disagree
in another fixed point of exactly the same system. -/
example (b : Bool) :
    Least (book b) (stage (book b) 2) ∧
    stage (book b) 2 liar = stage (book b) 2 teller ∧
    ∃ x, Fixed (book b) x ∧ x liar = .gap ∧ x teller = .trueOnly := by
  obtain ⟨x,f,t⟩ := (teller_choices b).2 .trueOnly
    (fun k => Bool.false_ne_true k.2)
  exact ⟨least b,rfl,x,f,liar_gap f,t⟩

/-- One initial hypothesis has two continuations, even though the Liar's
excluded middle must have the same positive verdict at the limit. -/
example (h : Name → Bool) :
    ∃ x y, AtOmega (book true) h x ∧ AtOmega (book true) h y ∧
      x liar ≠ y liar ∧ x excluded = y excluded := by
  obtain ⟨fixed,free⟩ := first_limit h
  obtain ⟨x,hx,a,_⟩ := free false
  obtain ⟨y,hy,b,_⟩ := free true
  exact ⟨x,y,hx,hy,by rw [a,b]; decide,
    (fixed _ hx).2.2.1.trans (fixed _ hy).2.2.1.symm⟩

/-- A fresh client of the general comparison. The first sentence is
a true fact and each subsequent sentence affirms the preceding one. -/
def chain : System Nat
  | 0 => ground true
  | n+1 => says n

example :
    (∀ i h, Settles chain h i true) ∧
    (∀ n, ∃ i, run chain (fun _ => false) n i = false) := by
  have reached (i : Nat) : stage chain (i+1) i = Evidence.ofBool true := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  refine ⟨fun i => grounded_settles (reached i),?_⟩
  intro n
  refine ⟨n,?_⟩
  induction n with
  | zero => rfl
  | succ n ih => exact ih

end Tests.StudyTruth
