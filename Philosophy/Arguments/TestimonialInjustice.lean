module

public import Philosophy.Arguments.TestimonialInjustice.Readings
public import Philosophy.Arguments.TestimonialInjustice.Comparison

/-!
# Fricker — Testimonial injustice

Apply grade and role tests to assessed claims. For access to assessment compare the separate
response of due consideration under the same targeted repair.
-/

@[expose] public section
namespace Philosophy.Arguments.TestimonialInjustice

namespace Revision
open Comparison

open Reconstruction

-- One question, such as whether a proposed motive is a live explanation.
structure HearingOf where
  actual : Option Nat
  repaired : Option Nat
  warranted : Option Nat
  prejudice : Bool

def denied (h : HearingOf) :=
  h.prejudice && h.warranted.isSome && h.repaired.isSome && h.actual.isNone
def total (h : HearingOf) (n : Option Nat → Nat) : Hearing :=
  {grade := ⟨n h.actual,n h.repaired,n h.repaired,n h.warranted⟩,
    prejudice := h.prejudice}
def credit (h : HearingOf) (rule : Hearing → Bool) :=
  h.actual.isSome && h.warranted.isSome && h.repaired.isSome &&
    rule (total h (fun k => k.getD 0))

def attended (h : HearingOf) := total h (fun k => k.isSome.toNat)
def consider (i : Nat) (_ : Unit) := i = 1

theorem earlier_meaning (h : HearingOf) :
    denied h = true ↔ rights (attended h) = true := by
  rcases h with ⟨_|a,_|b,_|c,p⟩ <;>
    simp [denied,attended,total,rights,displaced,choice,low]

theorem treatment (h : HearingOf) :
    denied h = true ↔ h.prejudice = true ∧ Withheld consider (attended h).grade := by
  rcases h with ⟨_|a,_|b,_|c,p⟩ <;>
    simp [denied,attended,total,Withheld,consider]

def neutral : Hearing := {grade := ⟨3,3,3,3⟩}

-- A zero after assessment is possible. A missing assessment has no such grade.
def considerIf (contradiction taboo : Bool) (after : Nat) : Option Nat :=
  if contradiction || taboo then none else some after
def reason (contradiction taboo : Bool) (after : Nat) : HearingOf :=
  ⟨considerIf contradiction taboo after,considerIf contradiction false after,
    considerIf contradiction false after,taboo⟩

def priorRule (r : Hearing → Bool) (h : HearingOf) := r neutral || credit h r

theorem raw (k : Nat) :
    priorRule low (reason false true k) = false ∧
    priorRule rights (reason false true k) = false ∧
    priorRule low (reason true true k) = false ∧
    priorRule rights (reason true true k) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem access (contradiction taboo : Bool) (k : Nat) :
    denied (reason contradiction taboo k) = true ↔ taboo = true ∧ contradiction = false := by
  cases contradiction <;> cases taboo <;> simp [denied,reason,considerIf]

theorem paired (k : Nat) :
    denied (reason false true k) = true ∧ denied (reason true true k) = false ∧
    (reason false true k).actual = none ∧ (reason false true k).repaired = some k ∧
    (reason true true k).repaired = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def erase (h : HearingOf) := total h (fun k => k.getD 0)
def zero : HearingOf := ⟨some 0,some 0,some 0,true⟩

theorem collapsed :
    erase (reason false true 0) = erase zero ∧
    denied (reason false true 0) = true ∧ denied zero = false ∧
    rights (erase (reason false true 0)) = false ∧
    rights (erase (reason false true 1)) = true := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem no_score :
    ¬ ∃ f : Hearing → Bool, ∀ h : HearingOf, f (erase h) = denied h := by
  rintro ⟨f,h⟩
  have k := h (reason false true 0)
  rw [collapsed.1, h] at k
  exact Bool.noConfusion k

def oldCase (h : Hearing) : HearingOf :=
  ⟨some h.grade.actual,some h.grade.repaired,some h.grade.due,h.prejudice⟩
def enlarged (h : Hearing) := rights h || denied (oldCase h)

theorem returns :
    enlarged = rights ∧ tests enlarged = [true,true,false,false,false,true,true,false] := by
  have e : enlarged = rights := by funext h; simp [enlarged,oldCase,denied]
  exact ⟨e,by rw [e,role]⟩

theorem wrong (h : HearingOf) (G W : Episode → Prop)
    (respect : Respect (stand (attended h)) G W)
    (attributed : G (attended h).grade) (loss : denied h = true) :
    W (attended h).grade :=
  ethical _ G _ respect attributed ((earlier_meaning ..).mp loss)

theorem duty_to_consider (h : HearingOf) (G W : Episode → Prop)
    (respect : Respect consider G W)
    (attributed : G (attended h).grade) (loss : denied h = true) :
    W (attended h).grade := by
  obtain ⟨a,d,r,n⟩ := ((treatment h).mp loss).2
  exact respect _ a attributed d n r

-- A shifted ordinal coding preserves the distinction between nonassessment
-- and the lowest degree of positive consideration.
def ordinal : Option Nat → Nat
  | none => 0
  | some n => n + 1

theorem two_sources (h : HearingOf) :
    low (total h ordinal) = (denied h || credit h low) := by
  rcases h with ⟨_|a,_|b,_|c,p⟩ <;>
    simp [low,total,ordinal,denied,credit] <;> grind

def lifted (h : Hearing) : Hearing :=
  {h with grade := ⟨h.grade.actual+1,h.grade.repaired+1,h.grade.clean+1,h.grade.due+1⟩, limit := h.limit.map Nat.succ}

theorem shifted (h : Hearing) : rights (lifted h) = rights h := by
  cases h with
  | mk g p c d k =>
    cases k <;> simp [lifted,rights,displaced,choice,low]

structure Background where
  conflict : Bool
  noticed : Bool
  deference : Bool

def hears (b : Background) (dropTaboo dropDeference : Bool) :=
  dropTaboo && (!b.deference || dropDeference) && !(b.conflict && b.noticed)
def assess (s : Bool) := if s then some 0 else none
def targeted (b : Background) : HearingOf :=
  ⟨assess (hears b false false),assess (hears b true false),assess (!b.conflict),true⟩

theorem one_repair (b : Background) :
    denied (targeted b) = true ↔ b.conflict = false ∧ b.deference = false := by
  rcases b with ⟨_|_,_|_,_|_⟩ <;> decide

def openCase : Background := ⟨false,false,false⟩
def hidden : Background := ⟨true,false,false⟩
def blocked : Background := ⟨false,false,true⟩
def doubly : Background := ⟨true,false,true⟩

theorem factorial :
    (∀ b, (targeted b).actual = none ∧ (targeted b).prejudice = true) ∧
    denied (targeted openCase) = true ∧
    ((targeted hidden).repaired = some 0 ∧ (targeted hidden).warranted = none ∧
      denied (targeted hidden) = false) ∧
    ((targeted blocked).repaired = none ∧ (targeted blocked).warranted = some 0 ∧
      denied (targeted blocked) = false) ∧
    ((targeted doubly).repaired = none ∧ (targeted doubly).warranted = none ∧
      denied (targeted doubly) = false) := by
  exact ⟨fun b => ⟨rfl,rfl⟩,by decide⟩

theorem combined :
    hears blocked true true = true ∧ hears blocked false true = false ∧
    hears blocked true false = false ∧
    ¬ Withheld consider (attended (targeted blocked)).grade ∧
    (targeted blocked).warranted = some 0 := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  intro h
  exact Bool.noConfusion (show false = true from (treatment _).mpr ⟨rfl,h⟩)

theorem renewed (c : Bool) :
    targeted ⟨c,true,false⟩ = reason c true 0 := by cases c <;> rfl

end Revision

end Philosophy.Arguments.TestimonialInjustice
end
