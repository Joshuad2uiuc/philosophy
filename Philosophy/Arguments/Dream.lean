module

public import Philosophy.Arguments.Dream.Readings
public import Philosophy.Arguments.Dream.Comparison

/-!
# Descartes — The dream argument

Restrict the reflective comparison to affirmations of the proposition at issue.
-/

@[expose] public section
namespace Philosophy.Arguments.Dream

namespace Revision
open Comparison

open Mode
structure Report where
  event : Occasion
  priorDream : Bool
  affirmsWake : Bool
  affirmsSleep : Bool := false

def listOf (xs : List Report) := xs.map Report.event
def judged (xs : List Report) := listOf (xs.filter Report.affirmsWake)
def safe (xs ys : List Report) := checks reflective (judged xs) (judged ys) awake
def singleIssue (xs : List Occasion) := xs.map (fun v => Report.mk v false true false)

theorem restored (xs : List Occasion) : judged (singleIssue xs) = xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    change v :: judged (singleIssue xs) = v :: xs
    rw [ih]
theorem prior_panel (r : Reading) (xs ys : List Occasion) (p : Occasion → Prop) :
    checks r (judged (singleIssue xs)) (judged (singleIssue ys)) p ↔
     checks r xs ys p := by rw [restored,restored]
theorem criterion (xs ys : List Report) :
    safe xs ys ↔ onlyDreamt (judged xs) ∧ onlyDreamt (judged ys) :=
  reflection _ _
def dream (b : Bool) := Report.mk (alternative deliberate) true b (!b)
def real := singleIssue pure
theorem old (b : Bool) :
    checks factual (listOf real) (listOf [dream b]) awake ∧
    ¬checks reflective (listOf real) (listOf [dream b]) awake := by
  simp [checks,secure,considered,factual,reflective,listOf,real,singleIssue,Comparison.pure,dream,
    now,alternative,awake,commits]
theorem content (b : Bool) :
    (dream b).priorDream = true ∧ (dream b).event.asleep = true ∧
    scene (dream b).event = scene now ∧ commits (dream b).event.mode ∧
    (safe real [dream b] ↔ b = false) := by
  refine ⟨rfl,rfl,rfl,.inr rfl,?_⟩
  rw [criterion,real,restored]
  cases b <;> simp [judged,listOf,dream,onlyDreamt,Comparison.pure,commits,alternative,now]

theorem projection (q : Comparison.Filter) (xs : List Report) (p : Occasion → Prop) :
    secure q (judged xs) p ↔ ∀ r ∈ xs, r.affirmsWake = true →
      q r.event.mode → p r.event := by
  simp [secure,judged,listOf,considered]; grind
theorem inadequate (judge : List Occasion → Prop) :
    ¬(∀ b, judge (listOf [dream b]) ↔ safe real [dream b]) := by
  intro h
  have pass := ((h false).trans (content false).2.2.2.2).mpr rfl
  have e := ((h true).trans (content true).2.2.2.2).mp pass
  cases e
theorem alternatives (b : Bool) :
    safe real [dream false,dream b] ↔ b = false := by
  change checks reflective (judged real) (judged [dream b]) awake ↔ _
  exact (content b).2.2.2.2

def assertsNow (xs : List Report) :=
  ∃ r ∈ xs, r.event = now ∧ r.affirmsWake = true ∧ commits r.event.mode
def simulated := Report.mk (alternative imagined) false true false
def silentNow := Report.mk now false false false
theorem uptake :
    (dream false).affirmsSleep = true ∧ silentNow.affirmsSleep = false ∧
    simulated.affirmsWake = true ∧ ¬ commits simulated.event.mode ∧
    safe [silentNow,simulated] [dream false] ∧
    ¬ assertsNow [silentNow,simulated] ∧
    assertsNow real ∧ safe real [dream false] := by
  refine ⟨rfl,rfl,rfl,by simp [simulated,alternative,commits],?_,?_,?_,
    (content false).2.2.2.2.mpr rfl⟩
  · rw [criterion]
    simp [onlyDreamt,judged,listOf,dream,silentNow,simulated,alternative,commits]
  · simp [assertsNow,silentNow,simulated,alternative,commits]
  exact ⟨⟨now,false,true,false⟩,by simp [real,singleIssue,Comparison.pure],rfl,rfl,.inr rfl⟩

end Revision

end Philosophy.Arguments.Dream
end
