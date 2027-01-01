module

public import Philosophy.Arguments.Recognition.Reconstruction

/-!
# Hegel — Lordship and bondage

Does this relation establish independent standing for the director in the given undertaking?
-/

@[expose] public section
namespace Philosophy.Arguments.Recognition

namespace Comparison
open Reconstruction

open Person
inductive Term where | pay | supply deriving DecidableEq
open Term
structure Arrangement where
  compelled : Bool := false
  assents : Bool := true
  regarded : Bool := true
  undertakes : Term → Bool := fun t => t == pay
  attributes : Term → Bool := fun t => t == pay
  jurisdiction : Term → Bool := fun t => t == pay

def encounter (a : Arrangement) := scene (a.compelled = true) (a.assents = true) (a.regarded = true)
def serves (a : Arrangement) := a.compelled || a.assents
def peer (a : Arrangement) := a.assents && a.regarded && !a.compelled

theorem service (a : Arrangement) : serves a = true ↔ actual (encounter a) lord worker := by
  simp [serves,actual,response,openTo,encounter,scene]

theorem practical (a : Arrangement) :
    peer a = true ↔ ∃ P, respects (encounter a) lord P ∧
      matters (encounter a) lord P (alone worker) := by
  rw [possible_confirmation]
  simp [peer,mutualStanding,openTo,alone,encounter,scene]

-- A claim about a specific responsibility needs an attributed
-- undertaking over which the other has standing to call for an answer.
def entered (a : Arrangement) (t : Term) := a.undertakes t && a.attributes t
def outstanding (a : Arrangement) (t : Term) (discharged : Bool) :=
  entered a t && a.jurisdiction t && !discharged
inductive Reading where | command | partnership | accountable deriving DecidableEq
open Reading
def status (m : Reading) (a : Arrangement) (t : Term) : Bool :=
  match m with
  | command => serves a
  | partnership => peer a
  | accountable => peer a && outstanding a t false

def commission : Arrangement := {}
def master : Arrangement :=
  {compelled := true,regarded := false,undertakes := fun _ => false,
    attributes := fun _ => false,jurisdiction := fun _ => false}
def tool : Arrangement := {regarded := false,jurisdiction := fun _ => false}
def splitWork : Arrangement :=
  {undertakes := fun _ => true,attributes := fun _ => true,jurisdiction := fun t => t == supply}
def hope : Arrangement := {attributes := fun _ => false}
def pressure : Arrangement := {compelled := true}
def walk : Arrangement := {assents := false}

theorem success (m : Reading) :
    status m commission pay = true ∧ serves master = true ∧
    status m splitWork supply = true ∧ serves walk = false := by cases m <;> decide

theorem obedience :
    status command master pay = true ∧ status command tool pay = true ∧
    status command splitWork pay = true ∧ status command hope pay = true ∧
    status command pressure pay = true := by decide

theorem standing :
    status partnership master pay = false ∧ status partnership tool pay = false ∧
    status partnership splitWork pay = true ∧ status partnership hope pay = true ∧
    status partnership pressure pay = false := by decide

theorem terms :
    status accountable master pay = false ∧ status accountable tool pay = false ∧
    status accountable splitWork pay = false ∧ status accountable hope pay = false ∧
    status accountable pressure pay = false := by decide

theorem disagreement (a : Arrangement) (t : Term) :
    (status partnership a t = true ∧ status accountable a t = false) ↔
    (∃ P, respects (encounter a) lord P ∧ matters (encounter a) lord P (alone worker)) ∧
      (a.undertakes t = false ∨ a.attributes t = false ∨ a.jurisdiction t = false) := by
  rw [← practical]
  simp [status,outstanding,entered]
  grind

theorem cost (a : Arrangement) (t : Term) :
    (status command a t = true ∧ status partnership a t = false) ↔
      a.compelled = true ∨ (a.assents = true ∧ a.regarded = false) := by
  simp [status,serves,peer]
  grind

theorem acceptance (a : Arrangement) (t : Term) :
    status accountable a t = true ↔
      peer a = true ∧ (outstanding a t false ≠ outstanding a t true) := by
  simp [status,outstanding]

theorem private_terms :
    encounter splitWork = encounter commission ∧ encounter commission = encounter hope ∧
    (∀ g, response (encounter splitWork) lord g = response (encounter hope) lord g) ∧
    status accountable {commission with undertakes := fun _ => false} pay = false ∧
    status accountable {splitWork with jurisdiction := fun _ => true} pay = true :=
  ⟨rfl,rfl,fun _ => rfl,rfl,rfl⟩

-- When payment is already made an answer may consist in a receipt.
-- The two possible challengers act in separate proceedings.
inductive Agent where | partner | court deriving DecidableEq
inductive Reply where | silent | receipt | tender deriving DecidableEq
open Agent Reply
def liable (a : Arrangement) (t : Term) (who : Agent) (raised : Bool) :=
  raised && entered a t && (who == court || a.jurisdiction t)
def adequate (paid : Bool) (r : Reply) :=
  if paid then r == receipt else r == tender
def permitted (a : Arrangement) (t : Term) (who : Agent) (raised paid : Bool) (r : Reply) :=
  !liable a t who raised || adequate paid r
def claimEffect (a : Arrangement) (t : Term) (who : Agent) (paid : Bool) :=
  permitted a t who false paid silent && !(permitted a t who true paid silent)
def accountableTo (a : Arrangement) (t : Term) (paid : Bool) :=
  peer a && claimEffect a t partner paid

theorem independent (a : Arrangement) (t : Term) (paid : Bool) :
    accountableTo a t paid = status accountable a t ∧
    (∀ x q, ∃ r, permitted a t x q paid r = true) := by
  constructor
  · simp [accountableTo,status,outstanding,claimEffect,permitted,liable,adequate]
    cases paid <;> simp [show (partner == court) = false by rfl,show (silent == receipt) = false by rfl,show (silent == tender) = false by rfl]
  · intro x q
    cases paid
    · exact ⟨tender,by simp [permitted,adequate]⟩
    · exact ⟨receipt,by simp [permitted,adequate]⟩

def joint : Arrangement := {splitWork with jurisdiction := fun _ => true}
def extraPayment (paid threatened : Bool) := !paid || threatened

theorem court_contrast :
    claimEffect joint pay partner true = true ∧
    claimEffect splitWork pay partner true = false ∧
    claimEffect joint pay court true = true ∧ claimEffect splitWork pay court true = true ∧
    claimEffect joint supply partner true = true ∧ claimEffect splitWork supply partner true = true ∧
    permitted joint pay partner true true receipt = true ∧
    permitted joint pay partner true true silent = false ∧
    permitted splitWork pay partner true true silent = true ∧
    extraPayment true false = false ∧ extraPayment true true = true := by decide

theorem demand (paid : Bool) :
    accountableTo commission pay paid = true ∧ accountableTo master pay paid = false ∧
    serves master = true ∧ accountableTo tool pay paid = false ∧
    accountableTo splitWork pay paid = false ∧ accountableTo splitWork supply paid = true ∧
    accountableTo hope pay paid = false ∧ accountableTo pressure pay paid = false ∧
    serves walk = false := by cases paid <;> decide

-- Contract procedures differ by who may initiate a review. In either
-- procedure a threatened director may pay twice outside the proceeding.
inductive Procedure where | signatory | depot deriving DecidableEq
def docket (p : Procedure) (t : Term) (who : Agent) :=
  who == court || p == .signatory || t == supply
def agreement (p : Procedure) : Arrangement :=
  {splitWork with jurisdiction := fun t => docket p t partner}
def conduct (p : Procedure) (t : Term) (paid threat : Bool) : Reply :=
  if extraPayment paid threat then tender
  else if docket p t partner then receipt else silent

theorem sabotage :
    conduct .signatory pay true false = receipt ∧
    conduct .depot pay true false = silent ∧
    conduct .depot pay true true = tender ∧
    accountableTo (agreement .depot) pay true = false ∧
    accountableTo (agreement .signatory) pay true = true ∧
    (∀ p, permitted (agreement p) pay partner true true (conduct p pay true false) = true) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro p
  cases p <;> rfl

end Comparison

end Philosophy.Arguments.Recognition
end
