module

public import Philosophy.Arguments.Mover.Reconstruction

/-!
# Nāgārjuna — The mover moves

Do the stated activities require two agents?
-/

@[expose] public section
namespace Philosophy.Arguments.Mover

namespace Comparison

open Reconstruction

variable {E P A K : Type}

def Local (act : E → P) (bear : P → A) (site : E → K) :=
  ∀ e f, site e = site f → bear (act e) = bear (act f) → act e = act f

def agentAt (act : E → P) (bear : P → A) (site : E → K) (k : K) (a : A) (e : E) :=
  site e = k ∧ bear (act e) = a

theorem transfer (act : E → P) (bear : P → A) (site : E → K)
    (each : ∀ e f, act e = act f → e = f) :
    Local act bear site ↔ ∀ k, ∀ route : Unit → E → Prop,
      attended route (agentAt act bear site k) →
      independent route () → pairOn route (agentAt act bear site k) () := by
  have one (k : K) := counting_exact (acts := agentAt act bear site k)
    (fun _ _ _ h g => h.2.symm.trans g.2)
  constructor
  · intro h k
    apply (one k).mpr
    exact fun _ e f he hf => each e f
      (h e f (he.1.trans hf.1.symm) (he.2.trans hf.2.symm))
  · intro h e f he eq
    exact congrArg act ((one (site f)).mp (h (site f)) (bear (act f)) e f
      ⟨he,eq⟩ ⟨rfl,rfl⟩)

inductive Kind where
  | walk | speak | look | hand | stand
  deriving DecidableEq

structure Frame where
  kind : Kind := .walk
  locus : Nat := 0
  time : Nat := 0
  deriving DecidableEq

structure Exercise where
  serial : Nat := 0
  frame : Frame := {}
  deriving DecidableEq

structure Pair where
  first : Exercise := {}
  other : Exercise := {}
  specified : Bool := false

inductive Count where
  | persons | powers | restricted
  deriving DecidableEq
open Count

/-- Each exercise is its own power token. Normalize the first bearer
    to false. The second is either the same or another person. -/
def possible (c : Count) (p : Pair) (b : Bool) :=
  (!(p.specified || p.first == p.other) || !b) &&
    (!(c == restricted && p.first.frame == p.other.frame && !b) || p.first == p.other)

def requiresPair (c : Count) (p : Pair) :=
  [false,true].all fun b =>
    !(possible c p b) || if c == powers then p.first != p.other else b

def reuse : Pair := {}
def doublingCase : Pair := {other := {serial := 1}}
def speech : Pair :=
  ⟨⟨0,⟨.speak,0,0⟩⟩,⟨1,⟨.look,0,0⟩⟩,true⟩
def later : Pair := {other := ⟨1,⟨.walk,0,1⟩⟩, specified := true}
def apart : Pair := {other := ⟨1,⟨.walk,1,0⟩⟩}
def anotherKind : Pair := {other := ⟨1,⟨.hand,0,0⟩⟩}

def sample (c : Count) :=
  (requiresPair c reuse, requiresPair c doublingCase,
   requiresPair c speech, requiresPair c later)

theorem basic :
    sample persons = (false,false,false,false) ∧
    sample powers = (false,true,true,true) ∧
    sample restricted = (false,true,false,false) := by decide

theorem examples (c : Count) :
    possible c reuse false = true ∧ possible c doublingCase true = true ∧
    possible c speech false = true ∧ possible c later false = true ∧
    possible c apart false = true ∧ possible c anotherKind false = true := by
  cases c <;> decide

theorem objections :
    possible persons doublingCase false = true ∧
    possible powers doublingCase false = true ∧
    possible restricted doublingCase false = false ∧
    possible restricted reuse false = true := by decide

theorem variation :
    (∀ p ∈ [later,apart,anotherKind], requiresPair powers p = true ∧
      requiresPair restricted p = false) ∧
    requiresPair restricted doublingCase = true := by
  constructor
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · decide

theorem one_mover (p : Pair) :
    possible restricted p false = false ↔
      p.first.frame = p.other.frame ∧ p.first ≠ p.other := by
  simp [possible]

def assigned (c : Count) (ground predicated : Exercise) :=
  requiresPair c ⟨ground,predicated,false⟩

theorem receiver (c : Count) :
    assigned c reuse.first reuse.first = false ∧
    assigned c reuse.first doublingCase.other = (c != persons) ∧
    (possible c doublingCase false = false ↔ c = restricted) := by
  cases c <;> decide

def standing (k : Kind) : Exercise := ⟨0,⟨k,0,0⟩⟩

theorem devadatta : Local (fun k : Kind => standing k) (fun _ => ())
    (fun k => (standing k).frame) ∧ standing .speak ≠ standing .look ∧
    standing .stand ≠ standing .speak ∧ standing .stand ≠ standing .look := by
  refine ⟨?_, by decide⟩
  intro e f h _
  simp [standing] at h
  rw [h]

end Comparison

end Philosophy.Arguments.Mover
end
