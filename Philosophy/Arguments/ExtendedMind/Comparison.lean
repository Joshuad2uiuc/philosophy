module

public import Philosophy.Arguments.ExtendedMind.Reconstruction

/-!
# Clark and Chalmers — The extended mind

Does the notebook comparison warrant attributing a specific belief before retrieval, including
when its user delegated updates?
-/

@[expose] public section
namespace Philosophy.Arguments.ExtendedMind

namespace Comparison

open Reconstruction

inductive Topic | museum | restaurant deriving DecidableEq
inductive By | self | assistant | directory deriving DecidableEq
inductive Rule | past | transparent | delegated deriving DecidableEq

structure File where
  data : Case
  writer : By
  terms : List Topic
  direct : Bool

def ordinary (n : Nat) : File := ⟨inga n,.self,[],true⟩
def record (n : Nat) (d : Bool) : File := ⟨otto n,.self,[],d⟩
def supplied (n : Nat) (topics : List Topic) (d : Bool) : File :=
  ⟨directory n,.assistant,topics,d⟩
def olivia (n : Nat) : File := ⟨directory n,.directory,[],true⟩
def lost (n : Nat) : File :=
  { supplied n [.museum] true with data := access (directory n) false }

def authorized (q : Topic) (x : File) :=
  x.writer = .assistant ∧ q ∈ x.terms

def prior (x : File) := history x.data = some true

def eligible (r : Rule) (x : File) :=
  match r with
  | .past => prior x
  | .transparent => x.direct = true
  | .delegated => prior x ∨ authorized .museum x

def signature (r : Rule) (x : File) := (guide x.data, eligible r x)
def credit (r : Rule) (x : File) := Forced ordinary (signature r) x

theorem anchors (r : Rule) (n : Nat) :
    signature r (ordinary n) = (some n,True) := by
  cases r <;> simp [signature,eligible,prior,ordinary,history,stored,inga,guide,endorsed,value]

theorem distinct (r : Rule) : Separates ordinary (signature r) := by
  intro p q h
  rw [anchors,anchors] at h
  exact Option.some.inj (congrArg Prod.fst h)

theorem consistent (r : Rule) :
    ∃ b, Anchored ordinary b ∧ Parity (signature r) b :=
  (anchor_criterion ..).mpr (distinct r)

theorem boundary (r : Rule) (x : File) (n : Nat) :
    credit r x n ↔ guide x.data = some n ∧ eligible r x := by
  unfold credit
  rw [parity_criterion (distinct r),anchors]
  simp [signature]

theorem open_when_unmatched (r : Rule) (x : File) (n : Nat)
    (no : ¬ eligible r x ∨ guide x.data = none) :
    ∃ b c, Anchored ordinary b ∧ Parity (signature r) b ∧
      Anchored ordinary c ∧ Parity (signature r) c ∧ ¬ b x n ∧ c x n := by
  let b := Least ordinary (signature r)
  let c := fun y k => b y k ∨ signature r x = signature r y
  have gap (k) : signature r x ≠ signature r (ordinary k) := by
    intro h
    have t := (boundary r x k).mp ((parity_criterion (distinct r) _ _).mpr h)
    exact no.elim (fun u => u t.2) (fun q => by rw [q] at t; cases t.1)
  have an : Anchored ordinary b := fun p q =>
    ⟨distinct r p q,fun h => congrArg (signature r ∘ ordinary) h⟩
  have pa : Parity (signature r) b := least_parity _ _
  refine ⟨b,c,an,pa,?_,?_,gap n,Or.inr rfl⟩
  · exact fun p q => ⟨fun h => (an p q).mp (h.resolve_right (gap p)),
      fun h => Or.inl ((an p q).mpr h)⟩
  · intro u v e k
    unfold c
    rw [pa u v e k,e]

theorem self_case (r : Rule) (n : Nat) (d : Bool) :
    credit r (record n d) n ↔ r ≠ .transparent ∨ d = true := by
  rw [boundary]
  cases r <;> simp [eligible,prior,record,history,otto,stored,outsideCore,guide,value,endorsed]

theorem delegation (r : Rule) (n : Nat) (d : Bool) (topics : List Topic) :
    credit r (supplied n topics d) n ↔
      (r = .transparent ∧ d = true) ∨ (r = .delegated ∧ Topic.museum ∈ topics) := by
  rw [boundary]
  cases r <;> simp [eligible,prior,authorized,supplied,history,directory,stored,outsideCore,
    guide,value,endorsed]

theorem network (r : Rule) (n : Nat) :
    credit r (olivia n) n ↔ r = .transparent := by
  rw [boundary]
  cases r <;> simp [eligible,prior,authorized,olivia,history,directory,stored,outsideCore,
    guide,value,endorsed]

theorem unavailable (r : Rule) (n : Nat) : ¬ credit r (lost n) n :=
  fun h => by cases ((boundary ..).mp h).1

def preserved (b : File → Nat → Prop) (before after : File) (n : Nat) :=
  b before n ∧ b after n

theorem lookup (r : Rule) (n : Nat) :
    credit r (record n true) n ∧
    ((∀ b, Anchored ordinary b → Parity (signature r) b →
       preserved b (olivia n) (record n true) n) ↔ r = .transparent) := by
  have later := (self_case r n true).mpr (Or.inr rfl)
  exact ⟨later,⟨fun k => (network ..).mp (fun b a h => (k b a h).1),
    fun e b a h => ⟨(network ..).mpr e b a h,later b a h⟩⟩⟩

theorem twin (r : Rule) (b : File → Nat → Prop) (h : Anchored ordinary b)
    (p : Parity (signature r) b) :
    b (record 53 true) 53 ∧ b (record 51 true) 51 ∧ ¬ b (record 51 true) 53 ∧
    (record 53 true).data.core = (record 51 true).data.core := by
  have a (n) := (self_case r n true).mpr (Or.inr rfl)
  have eq := (parity_criterion (distinct r) (record 51 true) 51).mp (a 51)
  exact ⟨a 53 b h p,a 51 b h p,fun k => (by decide : 51 ≠ 53)
    ((h _ _).mp ((p _ _ eq _).mp k)),rfl⟩

-- A mandate is active on [start,stop). Ending it is prospective.
-- Withdrawal of information is modeled by explicitly clearing that record.
def logAt (start stop issue : Nat) (topics : List Topic) (obey retain d : Bool)
    (n : Nat) : File :=
  let scope := if start ≤ issue ∧ issue < stop ∧ obey = true then topics else []
  { supplied n scope d with data := if retain then directory n else removed }

theorem mandate (start stop issue n : Nat) (topics : List Topic) (obey retain d : Bool) :
    credit .delegated (logAt start stop issue topics obey retain d n) n ↔
      retain = true ∧ start ≤ issue ∧ issue < stop ∧ obey = true ∧ Topic.museum ∈ topics := by
  rw [boundary]
  unfold logAt
  cases retain <;> simp [eligible,prior,authorized,supplied,history,directory,stored,outsideCore,
    guide,value,endorsed,removed,and_assoc]

theorem timing :
    let c := fun t obey keep =>
      credit .delegated (logAt 2 4 t [.museum] obey keep true 53) 53
    ¬ c 1 true true ∧ c 3 true true ∧ ¬ c 4 true true ∧
    ¬ c 3 false true ∧ ¬ c 3 true false := by
  simp [mandate]

end Comparison

end Philosophy.Arguments.ExtendedMind
end
