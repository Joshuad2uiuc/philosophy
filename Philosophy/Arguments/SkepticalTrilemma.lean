module

public import Philosophy.Arguments.SkepticalTrilemma.Readings
public import Philosophy.Arguments.SkepticalTrilemma.Comparison

/-!
# Agrippa — The skeptical trilemma

For the comparative demand on a demonstration assess the learner’s conviction in the premise
relative to the conclusion and its rival.
-/

@[expose] public section
namespace Philosophy.Arguments.SkepticalTrilemma

namespace Revision

open Reconstruction Comparison Claim View

variable {A : Type}

-- Scores for opposed principles are kept off the proof graph.
def firmer (strict : Bool) (rank : A → Nat) (against : A → Nat → Prop) (x y : A) :=
  rank x < rank y ∧ ∀ r, against y r →
    (if strict then r < rank y else r ≤ rank y)

def defend (strict : Bool) (n : A → A → Prop) (b : A → Prop)
    (rank : A → Nat) (against : A → Nat → Prop) (x : A) :=
  route finite n (fun y => b y ∧ firmer strict rank against x y) x

def ground (x : Claim) := x = emanations
def convictions (c g : Nat) : Claim → Nat
  | pores => c
  | emanations => g
def challenge (r : Nat) (x : Claim) (s : Nat) := x = emanations ∧ s = r

theorem structural (v : View) (_r : Nat) : route v observe ground pores :=
  (Comparison.start v).2.1

theorem comparison (strict : Bool) (c g r : Nat) :
    defend strict observe ground (convictions c g) (challenge r) pores ↔
      c < g ∧ (if strict then r < g else r ≤ g) := by
  constructor
  · rintro (⟨y,_,e,u,a⟩|⟨h,_⟩)
    · unfold ground at e
      subst y
      exact ⟨u,a r ⟨rfl,rfl⟩⟩
    · exact (h rfl).elim
  · rintro ⟨u,a⟩
    refine .inl ⟨emanations,.step .here ⟨rfl,rfl⟩,rfl,u,?_⟩
    rintro r ⟨_,rfl⟩
    exact a

theorem results (s : Bool) :
    defend s observe ground (convictions 2 4) (challenge 1) pores ∧
    ¬ defend s observe ground (convictions 2 4) (challenge 5) pores := by
  cases s <;> simp [comparison]

theorem returned (strict : Bool) (n : A → A → Prop) (b : A → Prop)
    (rank : A → Nat) (against : A → Nat → Prop) (x : A)
    (secure : ∀ y, Reach n x y → b y → firmer strict rank against x y) :
    defend strict n b rank against x ↔ route finite n b x := by
  constructor
  · rintro (⟨y,h,p,_⟩|z)
    · exact .inl ⟨y,h,p⟩
    · exact .inr z
  · rintro (⟨y,h,p⟩|z)
    · exact .inl ⟨y,h,p,secure y h p⟩
    · exact .inr z

-- Another relation records which errors remain live for the learner.
def protectedRoute (n : A → A → Prop) (b : A → Prop)
    (rank : A → Nat) (against live : A → Nat → Prop) (x : A) :=
  route finite n (fun y => b y ∧ firmer true rank against x y ∧
    ∀ r, against y r → ¬ live y r) x

def doubts (openError : Bool) (_ : Claim) (_ : Nat) := openError = true

theorem live_rival (r : Nat) (openError : Bool) :
    protectedRoute observe ground (convictions 2 4) (challenge r) (doubts openError) pores
      ↔ r < 4 ∧ openError = false := by
  constructor
  · rintro (⟨y,_,e,⟨_,a⟩,out⟩|⟨h,_⟩)
    · unfold ground at e
      subst y
      have o := out r ⟨rfl,rfl⟩
      cases openError
      · exact ⟨a r ⟨rfl,rfl⟩,rfl⟩
      · exact (o rfl).elim
    · exact (h rfl).elim
  · rintro ⟨u,rfl⟩
    refine .inl ⟨emanations,.step .here ⟨rfl,rfl⟩,rfl,⟨by decide,?_⟩,?_⟩
    · rintro _ ⟨_,rfl⟩
      exact u
    · exact fun _ _ => Bool.false_ne_true

theorem ties :
    defend false observe ground (convictions 2 4) (challenge 4) pores ∧
    ¬ defend true observe ground (convictions 2 4) (challenge 4) pores ∧
    ¬ defend false observe ground (convictions 4 4) (challenge 1) pores ∧
    defend true observe ground (convictions 2 4) (challenge 1) pores ∧
    ¬ protectedRoute observe ground (convictions 2 4) (challenge 1) (doubts true) pores := by
  simp [comparison,live_rival]

theorem regression (strict : Bool) (rank : Nat → Nat) (a : Nat → Nat → Prop) :
    route ordered Reconstruction.next noneGiven 0 ∧
    ¬ defend strict Reconstruction.next noneGiven rank a 0 := by
  refine ⟨(Comparison.line ordered).mpr (by decide),?_⟩
  rintro (⟨_,_,h,_⟩|⟨h,_⟩)
  · exact h
  · exact h rfl

end Revision

end Philosophy.Arguments.SkepticalTrilemma
end
