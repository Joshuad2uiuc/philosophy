module

public import Philosophy.Arguments.TheGiven.Readings
public import Philosophy.Arguments.TheGiven.Comparison

/-!
# Sellars — The Myth of the Given

Keep the external test for what was perceived. Evaluate an affirmative impression report
against its episode and the direct reporting capacity for it.
-/

@[expose] public section
namespace Philosophy.Arguments.TheGiven

namespace Revision

open Comparison
open Comparison.Source

inductive Route where | expression | signs | reflex
  deriving DecidableEq

structure Situation where
  objectView : Appraisal
  impression : Bool
  route : Route
  response : Bool
  trained : Bool
  dependable : Bool

def triangle : Appraisal := ⟨{fact := false},false⟩
def pupil : Situation := ⟨triangle,true,.expression,true,true,true⟩
def novice : Situation := {pupil with route := .signs}
def raw (s : Situation) : Appraisal :=
  ⟨{s.objectView.past with source := if s.route == .expression then appearance else bypass, answer := s.response, learned := s.trained, reliable := s.dependable},s.objectView.resolved⟩

theorem object_test :
    broad (raw pupil) = false ∧ broad (raw novice) = false ∧
    grounded (raw pupil) = false ∧ grounded (raw novice) = false := by decide

def redirect (s : Situation) : Appraisal :=
  ⟨{(raw s).past with fact := s.impression},s.objectView.resolved⟩

theorem bare :
    broad (redirect pupil) = true ∧ broad (redirect novice) = true ∧
    grounded (redirect pupil) = true ∧ grounded (redirect novice) = false := by decide

-- The impression report has its own confidence and route, independent of
-- the appearance of an external thing. Only affirmative reports are tested.
def entitled (s : Situation) :=
  s.route == .expression && s.response && s.impression && s.trained && s.dependable

def ascribe : Appraisal ⊕ Situation → Bool
  | .inl j => grounded j
  | .inr s => entitled s

theorem contrast : ascribe (.inr pupil) = true ∧ ascribe (.inr novice) = false ∧
    grounded pupil.objectView = false ∧ pupil.impression = true ∧
    novice.impression = true ∧ novice.dependable = true := by decide

theorem old :
    (∀ j, ascribe (.inl j) = grounded j) ∧
    examine (fun j => ascribe (.inl j)) = (true,false,false,false,true,false,false,true) :=
  ⟨fun _ => rfl,revised.1⟩

def apart (s : Situation) :=
  ({s with objectView := ⟨{s.objectView.past with content := none},s.objectView.resolved⟩}
    : Situation)

theorem misplaced :
    grounded (redirect (apart pupil)) = false ∧ entitled (apart pupil) = true ∧
    broad (redirect (apart pupil)) = true ∧
    entitled {pupil with trained := false} = false ∧
    entitled {pupil with impression := false} = false ∧
    entitled {pupil with route := .reflex} = false := by decide

variable {W V : Type}
def accurate (read : W → V) (episode : W → Bool) :=
  ∃ answer : V → Bool, ∀ w, answer (read w) = episode w

theorem discrimination (read : W → V) (episode : W → Bool) :
    accurate read episode ↔ ∀ x y, read x = read y → episode x = episode y := by
  classical
  constructor
  · rintro ⟨a,h⟩ x y eq
    rw [← h x,← h y,eq]
  · intro h
    refine ⟨fun v => decide (∃ x, read x = v ∧ episode x = true),?_⟩
    intro y
    by_cases b : episode y = true
    · simp [b,show ∃ x, read x = read y ∧ episode x = true from ⟨y,rfl,b⟩]
    · have bad : ¬ ∃ x, read x = read y ∧ episode x = true := by
        rintro ⟨x,e,g⟩
        exact b ((h x y e).symm.trans g)
      simp [bad,Bool.eq_false_iff.mpr b]

theorem split :
    accurate (fun s : Situation => s.impression) Situation.impression ∧
    ¬ accurate Situation.objectView Situation.impression := by
  refine ⟨⟨id,fun _ => rfl⟩,?_⟩
  intro q
  have bad : true = false := (discrimination _ _).mp q pupil
    {pupil with impression := false} rfl
  contradiction

def inspect (s : Situation) := s.objectView.past.content == some true

def linked (b : Bool) : Situation :=
  {pupil with impression := b, objectView := ⟨{triangle.past with content := some b},false⟩}

theorem cue :
    inspect pupil = pupil.impression ∧ pupil.trained = true ∧
    inspect {pupil with impression := false} ≠ false ∧
    (∀ b, inspect (linked b) = (linked b).impression ∧
      (linked b).objectView.past.fact = false) := by
  exact ⟨rfl,rfl,by decide,fun b => by cases b <;> decide⟩

theorem reroute (s : Situation) (h : s.dependable = false) :
    entitled s = false := by simp [entitled,h]

end Revision

end Philosophy.Arguments.TheGiven
end
