module

public import Philosophy.Arguments.Falsifiability.Readings
public import Philosophy.Arguments.Falsifiability.Comparison

/-!
# Popper — Falsifiability

For independent support from an old anomaly, compare what a separately fixed family predicts
without fitting to that datum.
-/

@[expose] public section
namespace Philosophy.Arguments.Falsifiability

namespace Revision

open Comparison Comparison.Site

abbrev Setting := Bool
def proposal (i : Setting) := table (some (if i then 1 else 0)) (some 5) none
def calibration (constrains : Bool) (i : Setting) :=
  if constrains && i then 4 else 5
def allowed (c : Bool) (i : Setting) := calibration c i = 5

theorem chronological (_c : Bool) :
    effect exceptionOnly = true ∧ progressive exceptionOnly routine true = false :=
  ⟨Comparison.chronology.2.2.2,Comparison.chronology.2.2.1⟩

def fixes {A : Type} (ok : A → Prop) (predict : A → Option Nat) (p : Option Nat) :=
  (∃ a, ok a) ∧ ∀ a, ok a → predict a = p

-- The retained fit and the corroborated departure are checked separately.
def excess {A : Type} (ok : A → Prop) (predict : A → Option Nat) :=
  keeps exceptionOnly true failed = true ∧
  overturned exceptionOnly true specimen = true ∧
  fails exceptionOnly failed specimen = true ∧
  failed specimen = exceptionOnly.primary specimen ∧
  fixes ok predict (failed specimen)

def independent (c : Bool) := excess (allowed c) (fun i => proposal i specimen)

theorem settings :
    (∀ i, keeps exceptionOnly true (proposal i) = true ∧
      proposal i earlier = exceptionOnly.primary earlier) ∧
    (∀ c, allowed c false ∧ proposal false = failed) ∧
    (∀ i, allowed false i) ∧ ¬ allowed true true := by
  refine ⟨by decide,fun c => ⟨by cases c <;> rfl,rfl⟩,fun i => by cases i <;> rfl,?_⟩
  unfold allowed
  decide

theorem calibration_test (c : Bool) : independent c ↔ c = true := by
  constructor
  · intro h
    cases c
    · have bad := h.2.2.2.2.2 true rfl
      contradiction
    · rfl
  · rintro rfl
    refine ⟨by decide,by decide,by decide,rfl,⟨false,rfl⟩,?_⟩
    intro i a
    cases i
    · rfl
    · exact (settings.2.2.2 a).elim

theorem returned (c : Bool) (h : independent c) :
    effect exceptionOnly = true ∧ excludes exceptionOnly = true ∧
    progressive exceptionOnly routine true = false ∧
    keeps exceptionOnly true failed = true :=
  ⟨(chronological c).1,Comparison.sound _ (chronological c).1,
    (chronological c).2,h.1⟩

def band (x : Nat) := if x = 1 then some 1 else some 0
def remain (x : Nat) := x < 3 ∧ x ≠ 1

theorem partial_fit :
    ¬ excess remain some ∧ fixes remain band (band 0) ∧ band 0 ≠ band 1 ∧
    ¬ fixes (fun x => x < 3) band (band 0) := by
  refine ⟨?_,⟨⟨0,by unfold remain; decide⟩,fun x h => by simp [band,h.2]⟩,by decide,?_⟩
  · intro h
    have bad := h.2.2.2.2.2 2 (by unfold remain; decide)
    contradiction
  · intro h
    have bad := h.2 1 (by decide)
    contradiction

def otherDetail (i : Bool) := table (some 0) (some 5) (some (if i then 2 else 4))

theorem same_value :
    excess (fun _ => True) (fun i => otherDetail i specimen) ∧
    otherDetail true extension ≠ otherDetail false extension ∧
    exceptionOnly.primary extension = none ∧
    ¬ excess (fun _ : Bool => False) (fun _ => some 0) := by
  exact ⟨⟨by decide,by decide,by decide,rfl,⟨true,trivial⟩,fun _ _ => rfl⟩,
    by decide,rfl,fun h => h.2.2.2.2.1.elim (fun _ => id)⟩

theorem selection :
    ¬ independent false ∧
    excess (fun i => allowed false i ∧ proposal i specimen = exceptionOnly.primary specimen)
      (fun i => proposal i specimen) := by
  exact ⟨fun h => Bool.false_ne_true ((calibration_test _).mp h),
    by decide,by decide,by decide,rfl,⟨false,rfl,rfl⟩,fun _ a => a.2⟩

-- A gate lists settings admitted under each hypothetical specimen reading.
def invariant {A : Type} (gate : Nat → A → Prop) :=
  ∀ u v a, gate u a ↔ gate v a

def selected (x : Nat) (i : Bool) := allowed false i ∧ proposal i specimen = some x

def warrant {A : Type} (gate : Nat → A → Prop) (predict : A → Option Nat) :=
  invariant gate ∧ excess (gate 0) predict

theorem retest (c : Bool) :
    (warrant (fun _ => allowed c) (fun i => proposal i specimen) ↔ c = true) ∧
    ¬ warrant selected (fun i => proposal i specimen) := by
  refine ⟨⟨fun h => (calibration_test c).mp h.2,
    fun e => ⟨fun _ _ _ => Iff.rfl,(calibration_test c).mpr e⟩⟩,?_⟩
  intro h
  have bad := ((h.1 0 1 false).mp ⟨rfl,rfl⟩).2
  contradiction

end Revision

end Philosophy.Arguments.Falsifiability
end
