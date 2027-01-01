module

public import Philosophy.Arguments.ProblemOfEvil.Reconstruction

/-!
# Mackie and Walton — The logical problem of evil

A good, knowledgeable agent must prevent the target harm when prevention has no qualifying
cost.
-/

@[expose] public section
namespace Philosophy.Arguments.ProblemOfEvil

namespace Comparison
open Reconstruction Reconstruction.Walton

inductive View where | all | loss | strict | sufficient deriving DecidableEq
open View
structure Offer where
  evil : Nat -- 0 means absent, distinct evils on opposing plans
  good : Nat
structure Menu where
  left : Offer
  right : Offer
def option (m : Menu) (b : Bool) := if b then m.right else m.left

def admissible (v : View) (p q : Offer) :=
  p.evil = 0 ∨ (v ≠ all ∧ (p.evil ≤ q.evil ∨
    (p.evil < p.good ∧ (v = loss ∨ (v = strict ∧ q.good ≤ p.good) ∨ q.good < p.good))))
def defensible (v : View) (m : Menu) (b : Bool) :=
  admissible v (option m b) (option m (!b))
def live (v : View) (m : Menu) := ∃ b, defensible v m b
def prevents (v : View) (m : Menu) := ∀ b, defensible v m b → b = true
def test (g h d : Nat) : Menu := ⟨⟨5,g⟩,⟨h,d⟩⟩

theorem viability (v : View) (m : Menu) :
    live v m ↔ v ≠ all ∨ m.left.evil = 0 ∨ m.right.evil = 0 := by
  constructor
  · rintro ⟨b,h⟩
    cases b <;> simp [defensible,admissible,option] at h <;> grind
  · rintro (r|r|r)
    · rcases Nat.le_total m.left.evil m.right.evil with l | l
      · exact ⟨false,.inr ⟨r,.inl l⟩⟩
      · exact ⟨true,.inr ⟨r,.inl l⟩⟩
    · exact ⟨false,.inl r⟩
    · exact ⟨true,.inl r⟩

theorem permission (v : View) (m : Menu) :
    prevents v m ↔ ¬admissible v m.left m.right := by
  constructor
  · exact fun h a => Bool.noConfusion (h false a)
  · intro h b a
    cases b
    · exact (h a).elim
    · rfl

theorem raw :
    (∀ g d, live all (test g 0 d) ∧ prevents all (test g 0 d)) ∧
    (∀ g h d, 0 < h → ¬ live all (test g h d)) := by
  simp [viability,permission,admissible,test]
  omega

theorem rowe (g h d : Nat) :
    live loss (test g h d) ∧ (prevents loss (test g h d) ↔ h < 5 ∧ g ≤ 5) := by
  simp [viability,permission,admissible,test]

-- Martin's finite target consists only of A. Prevention is a successful switch.
def narrow (b : Bool) : Interpretation Bool where
  inhabited := ⟨false⟩
  G x := x = false
  O x := x = false
  B y := y = true ∧ b = false
  C _ _ := True
  P x y := x = false ∧ y = true ∧ b = true

def covers (v : View) (m : Menu) :=
  ∀ b, defensible v m b → p09 (narrow b)

theorem restricted (v : View) (m : Menu) :
    (covers v m ↔ prevents v m) ∧
    (covers v m ↔ (∀ b, defensible v m b → p13 (narrow b))) := by
  have q : ∀ b, p09 (narrow b) ↔ b = true := by
    intro b
    cases b <;> simp [p09,narrow]
  have n : ∀ b, p13 (narrow b) ↔ b = true := by
    intro b
    cases b <;> simp [p13,narrow]
  simp [covers,prevents,q,n]

theorem receiver (b : Bool) :
    p08 (narrow b) ∧ p10 (narrow b) ∧ p12 (narrow b) ∧
    (p07 (narrow b) ↔ b = true) ∧ (p07 (narrow b) → p13 (narrow b)) := by
  have a : p08 (narrow b) := fun _ _ _ => True.intro
  have x : p10 (narrow b) := ⟨false,rfl,rfl⟩
  have t : p12 (narrow b) := by cases b <;> simp [p12,narrow]
  refine ⟨a,x,t,?_,fun h => step13 _ (step11 _ (step09 _ h a) x) t⟩
  cases b <;> simp [p07,narrow]

theorem revise (v : View) (g h d : Nat) (h1 : v = strict ∨ v = sufficient) :
    live v (test g h d) ∧
    (prevents v (test g h d) ↔ h < 5 ∧ (g ≤ 5 ∨ g < d ∨ v = sufficient ∧ g = d)) := by
  rcases h1 with rfl | rfl <;> simp [viability,permission,admissible,test] <;> omega

theorem return_to_scope (v : View) :
    (covers v (test 8 0 0) ↔ v = all) ∧
    (covers v (test 8 0 9) ↔ v ≠ loss) ∧
    live v (test 8 0 0) ∧ live v (test 8 0 9) := by
  cases v <;> simp [(restricted ..).1,viability,permission,test,admissible]

theorem equality (g h d : Nat) :
    prevents sufficient (test g h d) ∧ ¬prevents strict (test g h d) ↔
      h < 5 ∧ 5 < g ∧ g = d := by
  rw [(revise _ _ _ _ (.inr rfl)).2,(revise _ _ _ _ (.inl rfl)).2]
  simp
  omega

-- Both ways out are available. Each must be evaluated as a whole.
def switch (h : Nat) (b : Bool) : Offer := if b then ⟨h,8⟩ else ⟨0,0⟩
def mayStay (h : Nat) := ∀ b, admissible sufficient ⟨5,8⟩ (switch h b)

theorem coordinated (h : Nat) :
    (∃ b, (switch h b).evil < 5) ∧ (∃ b, (switch h b).good = 8) ∧
    (mayStay h ↔ 5 ≤ h) ∧ (¬ mayStay h ↔
      ∃ b, (switch h b).evil < 5 ∧ (switch h b).good = 8) ∧
    (∀ p, admissible sufficient (switch h false) p) := by
  refine ⟨⟨false, by simp [switch]⟩, ⟨true,rfl⟩, ?_, ?_, fun _ => .inl rfl⟩ <;>
    simp [mayStay,admissible,switch] <;> omega

theorem outside_scope :
    ¬ covers sufficient (test 8 6 9) ∧ defensible sufficient (test 8 6 9) false := by
  simp [(restricted ..).1,permission,defensible,admissible,test,option]
end Comparison

end Philosophy.Arguments.ProblemOfEvil
end
