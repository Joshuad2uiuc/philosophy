module

public import Philosophy.Arguments.TheGiven.Reconstruction

/-!
# Sellars — The Myth of the Given

Can one now ascribe perceptual knowledge of the feature in that episode?
-/

@[expose] public section
namespace Philosophy.Arguments.TheGiven

namespace Comparison

open Reconstruction

inductive Source where
  | appearance | bypass | odor
  deriving DecidableEq
open Source

structure Trial where
  sample : Bool
  light : Bool
  openNose : Bool
  reversed : Bool := false

def visible (t : Trial) := t.sample && t.light
def presented (t : Trial) := if t.reversed then !visible t else visible t
def say (s : Source) (t : Trial) :=
  match s with
  | appearance => presented t
  | bypass => visible t
  | odor => t.sample && t.openNose

def discriminates (pool : Trial → Prop) (x y : Source) :=
  ∃ t, pool t ∧ say x t ≠ say y t

theorem concealed (pool : Trial → Prop) :
    discriminates pool appearance bypass ↔ ∃ t, pool t ∧ t.reversed = true := by
  constructor
  · rintro ⟨t,h,e⟩
    refine ⟨t,h,?_⟩
    cases hr : t.reversed
    · simp [say,presented,hr] at e
    · rfl
  · rintro ⟨t,h,e⟩
    exact ⟨t,h,by simp [say,presented,e]⟩

theorem channel :
    discriminates (fun t => t.reversed = false) appearance odor ∧
    ¬discriminates (fun t => t.reversed = false) appearance bypass ∧
    discriminates (fun _ => True) appearance bypass := by
  refine ⟨⟨⟨true,true,false,false⟩,rfl,by decide⟩,?_,
    (concealed _).mpr ⟨⟨true,true,true,true⟩,trivial,rfl⟩⟩
  rw [concealed]
  simp

structure Episode where
  source : Source := .appearance
  content : Option Bool := some true
  fact : Bool := true
  answer : Bool := true
  learned : Bool := true
  reliable : Bool := true
  recalledOnly : Bool := false
  thenAccepted : Bool := true
  doubt : Bool := false

structure Appraisal where
  past : Episode
  resolved : Bool := false

def broad (j : Appraisal) :=
  let e := j.past
  e.learned && e.reliable && e.answer == e.fact && !e.recalledOnly &&
    (!e.doubt || j.resolved)

def matching (j : Appraisal) := broad j && j.past.content == some j.past.answer
def grounded (j : Appraisal) := matching j && j.past.source == appearance
def concurrent (j : Appraisal) := grounded j && j.past.thenAccepted

def looks : Episode := {}
def instrumentOnly : Episode := {learned := false}
def correction : Episode := {content := some false, recalledOnly := true}
def suspended : Episode := {thenAccepted := false, doubt := true}
def classifier : Episode := {source := .odor, content := none}
def accidental : Episode := {source := .bypass}
def examine (f : Appraisal → Bool) :=
  (f ⟨looks,false⟩, f ⟨instrumentOnly,false⟩, f ⟨correction,false⟩,
   f ⟨suspended,false⟩, f ⟨suspended,true⟩, f ⟨classifier,false⟩,
   f ⟨accidental,false⟩, f ⟨{accidental with source := appearance},false⟩)

theorem initial :
    examine broad = (true,false,false,false,true,true,true,true) ∧
    examine matching = (true,false,false,false,true,false,true,true) := ⟨rfl,rfl⟩

theorem revised :
    examine grounded = (true,false,false,false,true,false,false,true) ∧
    examine concurrent = (true,false,false,false,false,false,false,true) := ⟨rfl,rfl⟩

def recorded (s : Source) (t : Trial) : Appraisal :=
  ⟨{source := s, answer := say s t, content := some (presented t), fact := t.sample},false⟩

theorem unidentified :
    let t : Trial := ⟨true,true,true,false⟩
    (∀ u, u.reversed = false → say appearance u = say bypass u) ∧
    matching (recorded appearance t) = true ∧ matching (recorded bypass t) = true ∧
    grounded (recorded appearance t) = true ∧ grounded (recorded bypass t) = false := by
  refine ⟨?_, by decide⟩
  intro u h
  simp [say, presented, h]

def dispatch (uses present : Bool) :=
  if uses && present then appearance else bypass

theorem substitution :
    (∀ t : Trial, t.reversed = false → ∀ p,
      say (dispatch true p) t = say (dispatch false p) t) ∧
    dispatch true true ≠ dispatch false true ∧
    ∃ t, say (dispatch true true) t ≠ say (dispatch false true) t := by
  refine ⟨?_,by decide,⟨⟨true,true,true,true⟩,by decide⟩⟩
  intro t h p
  cases p <;> simp [say, dispatch, presented, h]

def fromChecks (r : Record) (knows : Bool) :=
  (recognized True r ↔ knows = true) ∧
    (grounded ⟨{looks with learned := knows},false⟩ = true ↔ knows = true)

theorem restored : fromChecks trained true ∧ fromChecks instrument false := by
  unfold fromChecks
  refine ⟨⟨?_, by decide⟩,⟨?_,by decide⟩⟩
  · exact iff_of_true identical_reports.2.1.2 rfl
  · refine iff_of_false (fun h => identical_reports.2.2.1 ⟨rfl,h⟩) (by decide)

end Comparison

end Philosophy.Arguments.TheGiven
end
