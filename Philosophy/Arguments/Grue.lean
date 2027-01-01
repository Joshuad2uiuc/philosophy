module

public import Philosophy.Arguments.Grue.Readings
public import Philosophy.Arguments.Grue.Comparison

/-!
# Goodman — Grue

Require clearance of eligible rivals. Derive a clash by a common unexamined object with opposed
predictions.
-/

@[expose] public section
namespace Philosophy.Arguments.Grue

namespace Revision

open Comparison

inductive Gem where | emerald | ruby | sapphire
  deriving DecidableEq
inductive Color where | red | green | blue
  deriving DecidableEq
abbrev Stone := Gem × Option Color
structure Forecast where
  early : Gem
  late : Gem
  tint : Color

def applies (p : Forecast) (x : Stone) :=
  x.1 == if x.2.isSome then p.early else p.late
def supportedOn (p : Forecast) (x : Stone) :=
  applies p x && x.2 == some p.tint
def sharedAt (b : Bool) (p q : Forecast) (x : Stone) :=
  x.2.isSome == b && applies p x && applies q x
def conflict (d : List Stone) (p q : Forecast) :=
  p.tint != q.tint && d.any (sharedAt false p q)

def encode (d : List Stone) (p : Forecast) (weight tag : Nat) : Law :=
  ⟨weight,0,d.any (supportedOn p),
   d.any (fun x => applies p x && x.2.isSome && x.2 != some p.tint),
   d.any (fun x => applies p x && x.2.isNone),tag⟩

def field (d : List Stone) (p q : Forecast) (k : Nat) : Field :=
  ⟨[encode d p 0 0,encode d q k 1],
    fun a b => a != b && conflict d p q⟩

def h6 : Forecast := ⟨.emerald,.ruby,.green⟩
def h7 : Forecast := ⟨.ruby,.ruby,.red⟩
def blue : Forecast := ⟨.sapphire,.ruby,.blue⟩
def old : List Stone := [(.emerald,some .green),(.ruby,some .red),(.ruby,none)]
def fresh : List Stone := [(.emerald,some .green),(.sapphire,some .blue),(.ruby,none)]

theorem comparison :
    old.any (sharedAt true h6 h7) = false ∧
    fresh.any (sharedAt true h6 blue) = false ∧
    conflict old h6 h7 = true ∧ conflict fresh h6 blue = true ∧
    later (field old h6 h7 1) (encode old h7 1 1) = (true,true,true) ∧
    later (field fresh h6 blue 0) (encode fresh h6 0 0) = (false,true,false) := by decide

theorem witness (d : List Stone) (p q : Forecast) :
    conflict d p q = true ↔
    p.tint ≠ q.tint ∧ p.late = q.late ∧ (p.late,none) ∈ d := by
  simp only [conflict,Bool.and_eq_true,bne_iff_ne,List.any_eq_true]
  constructor
  · rintro ⟨t,⟨g,c⟩,m,h⟩
    cases c with
    | none =>
      simp [sharedAt,applies] at h
      exact ⟨t,h.1.symm.trans h.2,by rw [← h.1]; exact m⟩
    | some x => simp [sharedAt] at h
  · rintro ⟨t,e,m⟩
    exact ⟨t,_,m,by simp [sharedAt,applies,e]⟩

def splitBlue : Forecast := {blue with late := .sapphire}
def deck := (.sapphire,none) :: fresh
theorem split :
    conflict deck h6 splitBlue = false ∧
    eligible (encode deck splitBlue 0 1) = true ∧
    revised (field deck h6 splitBlue 0) (encode deck h6 0 0) = true ∧
    revised (field deck h6 blue 0) (encode deck h6 0 0) = false := by decide

theorem no_joint (d : List Stone) (p q : Forecast) (k : Nat) (c : conflict d p q = true)
    (ok : revised (field d p q k) (encode d p 0 0) = true) :
    revised (field d p q k) (encode d q k 1) = false :=
  exclusive _ _ _ (by simp [field]) (by simp [field,encode,c]) ok

def commonSample (d : List Stone) (p q : Forecast) (k : Nat) : Field :=
  {field d p q k with clash := fun a b => a != b && d.any (sharedAt true p q) && conflict d p q}

theorem missed :
    revised (commonSample old h6 h7 1) (encode old h7 1 1) = true ∧
    revised (commonSample old h6 h7 1) (encode old h6 0 0) = true ∧
    revised (commonSample fresh h6 blue 0) (encode fresh h6 0 0) = true := by decide

theorem unsupported :
    conflict fresh h6 h7 = true ∧
    eligible (encode fresh h7 1 1) = false ∧
    revised (field fresh h6 h7 1) (encode fresh h6 0 0) = true ∧
    revised (field old h6 h7 1) (encode old h6 0 0) = false := by decide

theorem restore (d : List Stone) (p q : Forecast) (k : Nat)
    (h : conflict d p q = true) :
    field d p q k = pair (encode d p 0 0) (encode d q k 1) := by
  simp [field,pair,h]

theorem original :
    Reconstruction.Supports marked Reconstruction.green Reconstruction.green ∧
    Reconstruction.Supports marked Reconstruction.green (Reconstruction.recode marked Reconstruction.green) ∧
    Reconstruction.green true ≠ Reconstruction.recode marked Reconstruction.green true ∧
    later (standing 1) rival = (false,false,false) ∧
    later (standing 1) (plain 1) = (true,true,true) :=
  ⟨instance_pair.1,instance_pair.2.1,instance_pair.2.2,short.2.2.1,short.2.2.2.1⟩

end Revision

end Philosophy.Arguments.Grue
end
