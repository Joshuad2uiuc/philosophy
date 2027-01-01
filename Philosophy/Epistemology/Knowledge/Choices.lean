module

public import Philosophy.Epistemology.Knowledge.Goldman

/-!
# Case tables for the Gettier, Clark and Goldman comparison

Independent switches describe controlled variations of a case. The labels
on an answer are fixed by the four original predicates, even when no route
was used. No column asserts a general definition of knowledge.
-/

@[expose] public section
namespace Philosophy.Epistemology.Knowledge.Choices
open Goldman

structure Answers where
  jtb : Bool
  all : Bool
  some : Bool
  connected : Bool
  deriving Repr, DecidableEq

def Correct {p : Prop} {I : Type} (r : I → Path p) (a : Answers) : Prop :=
  (a.jtb = true ↔ (belief r).JTB) ∧
  (a.all = true ↔ EveryGround r) ∧
  (a.some = true ↔ SomeGround r) ∧
  (a.connected = true ↔ Connected r)

def letter (ride posted warrant rely : Bool) : Answers :=
  ⟨ride || (warrant && rely), warrant && rely && !ride, warrant && rely,
    posted && warrant && rely⟩

theorem letter_correct (ride posted warrant rely : Bool) :
    Correct (Barcelona.paths ride posted warrant rely) (letter ride posted warrant rely) := by
  simp only [Correct, letter, Barcelona.jtb_iff, Barcelona.all_iff, Barcelona.some_iff,
    Barcelona.letter_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, and_assoc, iff_self, and_self]

open Office Office.Person

def uses (a b : Bool) : Person → Prop
  | jones => a
  | brown => b

def sources (car job : Bool) : Sources :=
  ⟨fun i => i = jones ∧ car, fun i => i = brown ∨ job⟩

def office (a b car job : Bool) : Answers :=
  ⟨a || b, a && !b, a, a && car && job⟩

theorem office_correct (a b car job : Bool) :
    Correct (Office.paths (sources car job) (uses a b)) (office a b car job) := by
  simp [Correct, office, Office.jtb_iff, Office.full_iff, Office.some_iff,
    Office.connection_iff, sources, uses, and_assoc]

end Philosophy.Epistemology.Knowledge.Choices
