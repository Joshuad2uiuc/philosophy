module

public import Philosophy.Arguments.Luminosity.Readings
public import Philosophy.Arguments.Luminosity.Comparison

/-!
# Williamson — The argument against luminosity

For a designated belief compare the truth of the contents it would carry across nearby cases.
-/

@[expose] public section
namespace Philosophy.Arguments.Luminosity

namespace Revision

open Comparison Reconstruction

structure Change where
  original : Nat
  correct : Nat
  now : Option Nat
  sameVehicle : Bool

def fixedClaim (c : Change) : Token :=
  ⟨.judge,9,c.original == c.correct,c.now == some c.original,false⟩
def currentClaim (c : Change) : Token :=
  ⟨.judge,9,c.now == some c.correct,c.sameVehicle && c.now.isSome,false⟩

def guess : Change := ⟨438,193+245,some 338,true⟩
def feeling : Change := ⟨1,0,some 0,true⟩

def fails (r : Compare) (view : Change → Token) (c : Change) :=
  undercut r [view c] (real .judge)

theorem old (r : Compare) :
    ¬ fails r fixedClaim guess ∧ ¬ fails r fixedClaim feeling := by
  simp [fails,undercut,fixedClaim,guess,feeling]

theorem error (c : Change) :
    fails nearby currentClaim c ↔
      c.sameVehicle = true ∧ ∃ v, c.now = some v ∧ v ≠ c.correct := by
  cases c with
  | mk a b n s =>
    cases n <;> simp [fails,undercut,nearby,close,real,currentClaim]

theorem verdict :
    fails nearby currentClaim guess ∧ ¬ fails nearby currentClaim feeling := by
  simp [error,guess,feeling]

theorem unchanged (v x : Nat) :
    currentClaim ⟨v,x,some v,true⟩ = fixedClaim ⟨v,x,some v,true⟩ := by
  simp [currentClaim,fixedClaim]

def exits (i : Nat) := i = 0
def before (_ : Nat) := [real .judge]
def next (c : Change) (_ : Nat) := [currentClaim c]

theorem returned (c : Change) :
    (∀ K, bound 1 nearby exits before (next c) K → margin 1 exits K) ↔
      fails nearby currentClaim c := by
  rw [← Comparison.necessary]
  constructor
  · intro h
    exact h 0 (by decide) rfl (by simp [exits]) _ (by simp [before]) ⟨rfl,rfl⟩
  · intro e i _ _ _ x hx _
    simp [before] at hx
    subst x
    exact e

def wrong : Change := ⟨1,0,some 1,false⟩

theorem companion :
    fails nearby fixedClaim wrong ∧ ¬ fails nearby currentClaim wrong ∧
    fails nearby currentClaim {wrong with sameVehicle := true} ∧
    ¬ undercut nearby [currentClaim feeling,currentClaim wrong] (real .judge) := by
  simp [fails,undercut,nearby,close,fixedClaim,currentClaim,real,wrong,feeling]

-- When there are several vehicles, use a separate match at each route.
def foe (both : Bool) (_ : Nat) :=
  [err .judge 9,if both then err .meter 9 else {real .meter with signal := 9}]

def pair (_ : Nat) := [real .judge, real .meter]

theorem routes (b : Bool) :
    (∀ K, bound 1 nearby exits pair (foe b) K → margin 1 exits K) ↔ b = true := by
  rw [← Comparison.necessary]
  have sub : covered 1 nearby exits pair (foe b) ↔
      blocked nearby (pair 0) (foe b 0) :=
    ⟨fun h => h 0 (by decide) rfl (by simp [exits]),fun h _ _ _ _ => h⟩
  rw [sub]
  cases b <;> simp [blocked,undercut,nearby,close,eligible,pair,foe,real,err]

theorem controls : ¬ fails nearby currentClaim {guess with sameVehicle := false} ∧
    ¬ fails nearby currentClaim {feeling with now := none} := by
  simp [error]

theorem separately :
    (∀ K, bound 1 nearby exits before (next feeling) K → margin 1 exits K) ↔ False := by
  simp [returned,verdict.2]

end Revision

end Philosophy.Arguments.Luminosity
end
