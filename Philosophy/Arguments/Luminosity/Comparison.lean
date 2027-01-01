module

public import Philosophy.Arguments.Luminosity.Reconstruction

/-!
# Williamson — The argument against luminosity

Does a nearby error defeat the indicated route to knowledge at the last cold instant?
-/

@[expose] public section
namespace Philosophy.Arguments.Luminosity

namespace Comparison

open Reconstruction
inductive Route where | judge | speak | infer | meter
  deriving DecidableEq
structure Token where
  route : Route
  signal : Nat
  cold : Bool
  believes : Bool
  mediated : Bool

inductive Basis where
  | expression
  | appearance
  | received (r : Route) (s : Nat)
  deriving DecidableEq

def ground (x : Token) : Basis :=
  if x.route = .speak ∧ x.mediated = false then (if x.cold then .expression else .appearance)
  else .received x.route x.signal

abbrev Compare := Token → Token → Prop
def close (x y : Token) := x.route = y.route ∧ x.signal ≤ y.signal+1 ∧ y.signal ≤ x.signal+1
def exactBasis (x y : Token) := ground x = ground y
def undercut (r : Compare) (ys : List Token) (x : Token) :=
  ∃ y ∈ ys, r x y ∧ y.believes = true ∧ y.cold = false

def eligible (x : Token) := x.cold = true ∧ x.believes = true
def blocked (r : Compare) (xs ys : List Token) :=
  ∀ x ∈ xs, eligible x → undercut r ys x
def permits (r : Compare) (xs ys : List Token) :=
  ∃ x ∈ xs, eligible x ∧ ¬ undercut r ys x

theorem denial (r : Compare) (xs ys : List Token) :
    blocked r xs ys ↔ ¬ permits r xs ys := by
  constructor
  · rintro b ⟨x,m,h,q⟩
    exact q (b _ m h)
  · intro n x m h
    exact Classical.byContradiction (fun q => n ⟨x,m,h,q⟩)

def real (r : Route) : Token := ⟨r,10,true,true,false⟩
def err (r : Route) (s : Nat) : Token := ⟨r,s,false,true,false⟩
def test (r : Compare) (d : Nat) (f : Prop) :=
  undercut r [err .judge 10] (real .judge) ∧
  (undercut r [err .judge d] (real .judge) ↔ f) ∧
  ¬ undercut r [err .infer 10] (real .speak) ∧
  ¬ undercut r [⟨.judge,10,false,false,false⟩] (real .judge) ∧
  undercut r [err .judge 20] ⟨.judge,20,true,true,false⟩

def two := [err .judge 10,err .speak 10]
def allies (r : Compare) (f : Prop) :=
  (undercut r [err .speak 10] (real .speak) ↔ f) ∧
  blocked r [real .judge] [err .judge 10] ∧
  (blocked r [real .judge,real .speak] two ↔ f) ∧
  permits r [real .judge,real .meter] [err .judge 10]

theorem procedures : test close 9 True ∧ allies close True := by
  simp [test,allies,two,permits,blocked,undercut,eligible,close,real,err]

theorem grounds : test exactBasis 9 False ∧ allies exactBasis False := by
  simp [test,allies,two,permits,blocked,undercut,eligible,exactBasis,ground,real,err]

def nearby (x y : Token) := close x y ∧ x.mediated = y.mediated ∧
  (x.route = .speak → x.mediated = false → exactBasis x y)

theorem mixed : test nearby 9 True ∧ allies nearby False := by
  simp [test,allies,two,permits,blocked,undercut,eligible,nearby,close,exactBasis,ground,real,err]

theorem protection (ys : List Token) (x : Token) (e : eligible x) (h : x.route = .speak)
    (d : x.mediated = false) : ¬ undercut nearby ys x := by
  rintro ⟨y,_,⟨a,m,b⟩,_,falseY⟩
  have t : y.route = .speak := a.1.symm.trans h
  have g := b h d
  simp [exactBasis,ground,t,h,falseY,e.1,d, m.symm.trans d] at g

def apparent (x : Token) := (x.route,x.signal,x.believes)
def classified (x : Token) : Token := {x with mediated := true}

theorem reports :
    let a := real .speak
    let b := err .speak 10
    apparent a = apparent (classified a) ∧ apparent b = apparent (classified b) ∧
    ¬ undercut nearby [b] a ∧ undercut nearby [classified b] (classified a) := by
  simp [apparent,classified,real,err,undercut,nearby,close,exactBasis,ground]

abbrev Menu := Nat → List Token
variable (n : Nat) (r : Compare) (C : Profile) (X Y : Menu)

def bound (K : Profile) := ∀ i, i ≤ n → K i → C i ∧ permits r (X i) (Y i)
def covered := ∀ i, i < n → C i → ¬ C (i+1) → blocked r (X i) (Y i)

theorem necessary :
    covered n r C X Y ↔ ∀ K, bound n r C X Y K → margin n C K := by
  constructor
  · intro h K b i l k
    obtain ⟨t,p⟩ := b i (Nat.le_of_lt l) k
    exact Classical.byContradiction (fun no => (denial _ _ _).mp (h i l t no) p)
  · intro h i l t no
    apply (denial _ _ _).mpr
    intro p
    let k : Profile := fun j => C j ∧ permits r (X j) (Y j)
    exact no (h k (fun _ _ => id) i l ⟨t,p⟩)

theorem morning (e : ends n C) (c : covered n r C X Y)
    (P K : Profile) (att : attends n P K) (lim : bound n r C X Y K) :
    ∃ i, i < n ∧ C i ∧ ¬ C (i+1) ∧ ¬ K i ∧ ¬ P i :=
  countercase e att ((necessary _ _ _ _ _).mp c _ lim)

theorem opportunity (xs ys : List Token) :
    blocked r xs ys ↔
      ∀ P K : Profile, attends 1 P K → (K 0 → permits r xs ys) → ¬ P 0 := by
  constructor
  · intro h P K att lim p
    exact (denial _ _ _).mp h (lim (att 0 (by decide) p))
  · intro h
    apply (denial _ _ _).mpr
    intro p
    exact h (fun i => i = 0) (fun i => i = 0) (fun _ _ => id) (fun _ => p) rfl

end Comparison

end Philosophy.Arguments.Luminosity
end
