module

public import Philosophy.Arguments.Retention.Readings
public import Philosophy.Arguments.Retention.Comparison

/-!
# Husserl — Retention and the melody

For continuity of awareness require the earlier modification itself to be carried forward.
-/

@[expose] public section
namespace Philosophy.Arguments.Retention

namespace Revision

open Comparison Reconstruction

def phase (m : Bool) (i age : Nat) := showAt m (i+age) age
def change (m : Bool) (i : Nat) (_parent : Act → Act) :=
  (phase m i 1).origin = (phase m i 2).origin ∧ phase m i 1 ≠ phase m i 2

theorem archive (m : Bool) (i : Nat) (f : Act → Act) :
    change m i f ↔ m = false := by
  cases m <;> simp [change,phase,showAt]

def step (a : Act) : Act := ⟨a.origin,a.phase - 1⟩
def lookup (a : Act) : Act := ⟨a.origin,a.origin⟩
def follows (f : Act → Act) (i age : Nat) :=
  (phase false i age).origin = (phase false i (age+1)).origin ∧
  phase false i age ≠ phase false i (age+1) ∧ f (phase false i (age+1)) = phase false i age

theorem comparison (i age : Nat) :
    follows step i age ∧ (follows lookup i age ↔ age = 0) := by
  simp [follows,phase,step,lookup,showAt]

theorem returned (i age : Nat) (s : Nat → Nat) :
    pitch s (phase false i (age+1)) = retained s (i+age) age ∧
    phase false i (age+1) ≠ phase false i age ∧
    ¬ double false (phase false i age) (phase false i (age+1)) := by
  have h := Comparison.object s (i+age) age 1 (by omega) false
  refine ⟨by simpa [phase,Nat.add_assoc] using h.2.1,?_,?_⟩
  · simpa [phase,Nat.add_assoc] using h.2.2
  · simp [double,fresh,phase,showAt]

abbrev Token := Bool × Act
def linked (parent : Token → Token) (b : Bool) (i n : Nat) :=
  ∀ k, k < n → parent (b,phase false i (k+1)) = (b,phase false i k)
def through (x : Token) : Token := (x.1,step x.2)
def cross (x : Token) : Token := (!x.1,step x.2)
def gap (x : Token) : Token :=
  if x.2.phase = x.2.origin+2 then cross x else through x

theorem continuous (i n : Nat) (b : Bool) : linked through b i n := by
  intro k _
  exact Prod.ext rfl (comparison i k).1.2.2

theorem crossing (i : Nat) (b : Bool) :
    (∀ x, (cross x).2 = (through x).2) ∧ ¬ linked cross b i 2 ∧
    gap (b,phase false i 3) = (b,phase false i 2) ∧ ¬ linked gap b i 3 := by
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · intro h
    have e : (!b) = b := congrArg Prod.fst (h 1 (by decide))
    cases b <;> contradiction
  · simp [gap,phase,through,step,showAt]
  · intro h
    have e := congrArg Prod.fst (h 1 (by decide))
    cases b <;> simp [gap,phase,cross,showAt] at e

def iterateParent (p : Token → Token) (x : Token) : Nat → Token
  | 0 => x
  | n+1 => p (iterateParent p x n)

theorem earlier (p : Token → Token) (i n : Nat) (b : Bool) (h : linked p b i n)
    (k : Nat) (le : k ≤ n) :
    iterateParent p (b,phase false i n) k = (b,phase false i (n-k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterateParent,ih (by omega),show n-k = n-(k+1)+1 by omega,h _ (by omega)]

def directory (x : Token) : Token := (x.1,lookup x.2)

theorem tests (b : Bool) (i : Nat) :
    linked through b i 2 ∧ ¬ linked directory b i 2 := by
  refine ⟨continuous _ _ _,?_⟩
  intro h
  have e := congrArg Prod.snd (h 1 (by decide))
  simp [directory,lookup,phase,showAt] at e

end Revision

end Philosophy.Arguments.Retention
end
