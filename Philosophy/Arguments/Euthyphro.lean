module

public import Philosophy.Arguments.Euthyphro.Readings
public import Philosophy.Arguments.Euthyphro.Comparison

/-!
# Plato — The Euthyphro dilemma

Keep each god’s warranted approval as a test for unanimous love. The further service account
requires a just act assisting in the gods’ work.
-/

@[expose] public section
namespace Philosophy.Arguments.Euthyphro

namespace Revision
open Comparison

variable {G X T : Type}
def approval (f : G → Facts) := ∀ j l, accepts f j l → ∀ g, l g
def approved (_ : Bool) : Facts := {just := true}
theorem inherited :
    each clear (approved false) (approved true) = true ∧
    shared (approved false) (approved true) = true ∧ approval approved :=
  ⟨rfl,rfl,(entitlement _).mpr (fun _ => rfl)⟩

structure Work (T : Type) where
  just : Prop
  assigned : T → Prop
  assists : T → Prop
  improves : Prop

def service (a : Work T) (divine : T → Prop) :=
  a.just ∧ ∃ t, a.assists t ∧ divine t
def forced (a : Work T) := ∀ d, (∀ t, a.assigned t → d t) → service a d

theorem criterion (a : Work T) :
    forced a ↔ a.just ∧ ∃ t, a.assists t ∧ a.assigned t := by
  constructor
  · exact fun h => h a.assigned (fun _ u => u)
  · rintro ⟨j,t,h,u⟩ d grant
    exact ⟨j,t,h,grant t u⟩

inductive Assignment where | settlement | voyage deriving DecidableEq
open Assignment
def clerk (authorized : Bool) : Work Assignment :=
  ⟨True,fun t => t = settlement ∧ authorized = true,fun t => t = settlement,False⟩

theorem cases_of_work :
    forced (clerk true) ∧ ¬ forced (clerk false) ∧
    ¬ (clerk true).improves ∧ ¬ (clerk false).improves ∧
    (clerk true).just ∧ (clerk false).just ∧
    (∃ d, (∀ t, (clerk false).assigned t → d t) ∧ ¬ service (clerk false) d) ∧
    (∃ d, (∀ t, (clerk false).assigned t → d t) ∧ service (clerk false) d) := by
  refine ⟨(criterion ..).mpr ⟨trivial,settlement,rfl,rfl,rfl⟩,?_,id,id,trivial,trivial,
    ⟨fun t => t = voyage,?_,?_⟩,⟨fun t => t = settlement,fun _ h => h.1,trivial,settlement,rfl,rfl⟩⟩
  · simp [criterion,clerk]
  · simp [clerk]
  · simp [service,clerk]

theorem strict_part (f : X → G → Facts) (w : X → Work T)
    (unanimous : ∀ x, (w x).just → ∀ g, (f x g).just = true)
    (proper : ∃ x, (w x).just ∧ ¬ forced (w x)) :
    ¬ (∀ x, approval (f x) → forced (w x)) := by
  rintro h
  obtain ⟨x,j,n⟩ := proper
  apply n
  apply h
  apply (entitlement _).mpr
  intro g
  simp [clear,unanimous x j g]

theorem bridge (f : X → G → Facts) (w : X → Work T) :
    (∀ x, approval (f x) ↔ forced (w x)) ↔
    ∀ x, (∀ g, clear (f x g) = true) ↔
      (w x).just ∧ ∃ t, (w x).assists t ∧ (w x).assigned t := by
  simp only [approval,entitlement,criterion]

theorem unchanged (f : G → Facts) (h : approval f) :
    (verdict f).holds () (verdict f).piety ∧
    (∃ e, (verdict f).Unified e) ∧
    ¬(∃ e, ({verdict f with approved:=0} : Reconstruction.Scene Unit G Nat).Unified e) :=
  return_test f ((entitlement f).mp h)

theorem return_panel :
    tests (each clear) = [true,true,false,false,false,true,false,true] ∧
    tests shared = [true,true,false,false,false,true,false,false] :=
  ⟨individual,one_reason⟩

def diverges : Work Assignment := {(clerk false) with assigned := fun t => t = voyage}
theorem the_same_task :
    (∃ t, diverges.assigned t) ∧ (∃ t, diverges.assists t) ∧
    diverges.just ∧ ¬ forced diverges ∧ approval approved := by
  refine ⟨⟨voyage,rfl⟩,⟨settlement,rfl⟩,trivial,?_,inherited.2.2⟩
  simp [criterion,diverges,clerk]

theorem actual_gap :
    let work := clerk false
    let duties := fun t => t = voyage
    (∀ t, work.assigned t → duties t) ∧ work.just ∧ approval approved ∧
      ¬ service work duties :=
  ⟨by simp [clerk],trivial,inherited.2.2,by simp [service,clerk]⟩

def realizes (w : X → Work T) (tasks : T → Prop) :=
  ∀ x t, (w x).assigned t → tasks t
def extension (w : X → Work T) (tasks : T → Prop) (f : X → G → Facts) :=
  ∀ x, approval (f x) ↔ service (w x) tasks

theorem impossible (w : X → Work T) (tasks : T → Prop) (f : X → G → Facts)
    (separate : ∃ x, (w x).just ∧ ¬ service (w x) tasks)
    (knows : ∀ x, (w x).just → ∀ g, (f x g).just = true) :
    ¬ extension w tasks f := by
  rintro same
  obtain ⟨x,j,n⟩ := separate
  apply n
  apply (same x).mp
  exact (entitlement _).mpr (fun g => by simp [clear,knows x j g])

def jobs (x : Bool) : Work Assignment :=
  if x then ⟨True,fun t => t = voyage,fun t => t = voyage,False⟩ else clerk false
def judgments (_ : Bool) := approved

theorem alternative :
    ¬ forced (jobs false) ∧
    realizes jobs (fun _ => True) ∧ extension jobs (fun _ => True) judgments ∧
    realizes jobs (fun t => t = voyage) ∧
    ¬ extension jobs (fun t => t = voyage) judgments := by
  refine ⟨cases_of_work.2.1,fun _ _ _ => trivial,?_,?_,?_⟩
  · intro x
    refine ⟨fun _ => ?_,fun _ => inherited.2.2⟩
    cases x
    · exact ⟨trivial,settlement,rfl,trivial⟩
    · exact ⟨trivial,voyage,rfl,trivial⟩
  · intro x t h
    cases x
    · simp [jobs,clerk] at h
    · exact h
  · exact impossible _ _ _ ⟨false,trivial,actual_gap.2.2.2⟩ (fun _ _ _ => rfl)

theorem shared_work (d : Assignment → Prop) (h : realizes clerk d) :
    service (clerk false) d :=
  ⟨trivial,settlement,rfl,h true settlement ⟨rfl,rfl⟩⟩

end Revision

end Philosophy.Arguments.Euthyphro
end
