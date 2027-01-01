module

public import Philosophy.Arguments.Ressentiment.Reconstruction

/-!
# Nietzsche — Ressentiment and the slave revolt in morality

When has a participant actually come to value restraint in the way Nietzsche describes?
-/

@[expose] public section
namespace Philosophy.Arguments.Ressentiment

namespace Comparison
open Reconstruction Reconstruction.Trait
structure Person where
  grudge : Bool
  condemnsFromIt : Bool
  byOpposition : Bool
  accepts : Bool
  promotes : Bool
  received : Bool
  senses : Bool
  avoids : Bool

abbrev Rule := Person → Bool
def publicMark (p : Person) := p.promotes && p.byOpposition
def fromWithin (p : Person) := p.grudge && p.condemnsFromIt && p.byOpposition && p.accepts
def independent (p : Person) := fromWithin p && !p.received
def disavow (p : Person) := fromWithin p && p.senses && p.avoids

def speaker : Person := ⟨true,true,true,true,true,false,false,false⟩
def believer := {speaker with senses:=true,avoids:=true}
def strategist := {speaker with accepts:=false,senses:=true}
def priest := {strategist with grudge:=false,condemnsFromIt:=false}
def convert := {speaker with promotes:=false,received:=true}
def applause := {convert with grudge:=false,condemnsFromIt:=false}
def prior := {speaker with byOpposition:=false,promotes:=false}
def quiet := {believer with promotes:=false}

abbrev Cast := List Person
def group (r : Rule) (models : List Cast) :=
  models.all fun ps => ps.any r
def particular (r : Rule) (i : Nat) (models : List Cast) :=
  models.all fun ps => (ps[i]?).any r
def congregation := [[priest,convert]]
def boasting := [[strategist],[believer],[speaker]]
def tests (r : Rule) :=
  [group r [[speaker]], group r [[believer]], group r [[strategist]],
   particular r 1 congregation, particular r 0 congregation,
   group r [[strategist,applause]], particular r 0 boasting,
   group r [[prior]], group r [[quiet]]]
theorem expression : tests publicMark =
    [true,true,true,false,true,true,true,false,false] := by decide
theorem self_made : tests independent =
    [true,true,false,false,false,false,false,false,true] := by decide
theorem approval : tests fromWithin =
    [true,true,false,true,false,false,false,false,true] := by decide
theorem evasion : tests disavow =
    [false,true,false,false,false,false,false,false,true] := by decide

def speech (p : Person) := (p.promotes,p.byOpposition)
theorem open_motive :
    speech strategist = speech believer ∧ speech strategist = speech speaker ∧
    ¬fromWithin strategist = true ∧ fromWithin believer = true ∧
    disavow believer = true ∧ disavow speaker = false := by decide

theorem different :
    group fromWithin [[strategist,speaker],[speaker,strategist]] = true ∧
    particular fromWithin 0 [[strategist,speaker],[speaker,strategist]] = false ∧
    particular fromWithin 1 [[strategist,speaker],[speaker,strategist]] = false := by decide

-- Block one source of support at a time. The other might still suffice.
def assent (p : Person) (independentBasis suppress block : Bool) :=
  (p.accepts && p.byOpposition && p.condemnsFromIt && p.grudge && !suppress) || (independentBasis && !block)

theorem sufficient (p : Person) (independentBasis : Bool) :
    fromWithin p = true ↔
    ∃ block, assent p independentBasis false block = true ∧
      assent p independentBasis true block = false := by
  constructor
  · intro h; exact ⟨true,by simp [assent,fromWithin] at *; grind⟩
  · rintro ⟨b,h,k⟩
    simp [assent,fromWithin] at *; grind

theorem pivotal (p : Person) (independentBasis : Bool) :
    (assent p independentBasis false false = true ∧
      assent p independentBasis true false = false) ↔
      fromWithin p = true ∧ independentBasis = false := by
  simp [assent,fromWithin]; grind

theorem old_ground :
    (∀ suppress, assent speaker true suppress false = assent prior true suppress false) ∧
    assent speaker true false true = true ∧ assent prior true false true = false ∧
    prior.grudge = true ∧ prior.condemnsFromIt = true ∧ prior.accepts = true ∧
    fromWithin prior = false := by decide

-- Restrict the historical portrait to one supplied grievance and its object.
def record (p : Person) : History Unit Trait :=
  {lamb admired with nursed := fun _ => p.grudge = true,
                     image := fun _ t => t = force ∧ p.condemnsFromIt = true}
theorem historical (p : Person) :
    fromWithin p = true ↔ praises (record p) restraint ∧
      p.byOpposition = true ∧ p.accepts = true := by
  simp [fromWithin,praises,condemns,grievance,record,lamb,contrary,and_assoc]

theorem mismatch :
    praises (record strategist) restraint ∧
    ¬fromWithin strategist = true ∧ fromWithin convert = true ∧
    ¬praises (record applause) restraint := by
  simp [strategist,record,praises,condemns,grievance,contrary,lamb,
    fromWithin,convert,applause,speaker]

theorem value_open (p : Person) (h : fromWithin p = true) :
    (∃ need, helps receivers need (praises (record p) restraint)) ∧
    (∃ need, hurts receivers need (praises (record p) restraint)) := by
  exact (same_history _ _ _).mpr ⟨((historical p).mp h).1,true,trivial,trivial,trivial⟩
end Comparison

end Philosophy.Arguments.Ressentiment
end
