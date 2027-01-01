module

public import Std

/-!
# Sellars — The Myth of the Given

Must someone who immediately reports green also be able to defend the reliability of that
report?
-/

@[expose] public section
namespace Philosophy.Arguments.TheGiven

namespace Reconstruction

/-- A response disposition. An off-standard lamp or a faulty channel
    makes even a white card trigger the green report. -/
def reports (fault neutral green : Bool) : Bool := green || fault || !neutral

structure Setup where
  earlierFault : Bool
  fault : Bool
  neutral : Bool
  green : Bool

def actual : Setup := ⟨false, false, true, true⟩

def token (w : Setup) := reports w.fault w.neutral w.green

def law (w : Setup) : Prop :=
  ∀ sample, reports w.fault true sample = true → sample = true

theorem reliable_iff (w : Setup) : law w ↔ w.fault = false := by
  constructor
  · intro reliable
    cases eq : w.fault
    · rfl
    · have bad := reliable false (by simp [reports, eq])
      cases bad
  · intro safe sample
    simp [reports, safe]

def responsible (w : Setup) := law w ∧ w.neutral = true

theorem indicator {w : Setup} (ok : responsible w) (says : token w = true) :
    w.green = true := by
  apply ok.1 w.green
  simpa [token, ok.2] using says

inductive Test where
  | pastGreen | pastWhite | light | freshWhite | label
  deriving DecidableEq
open Test

abbrev Record := Test → Prop

/-- What the speaker can cite. The label concerns this object directly.
    White-card tests take place under independently controlled light. -/
def reading (w : Setup) : Test → Bool
  | pastGreen => reports w.earlierFault true true
  | pastWhite => reports w.earlierFault true false
  | light => w.neutral
  | freshWhite => reports w.fault true false
  | label => w.green

def compatible (stable : Prop) (R : Record) (w : Setup) : Prop :=
  token w = token actual ∧ (stable → w.earlierFault = w.fault) ∧
  ∀ k, R k → reading w k = reading actual k

def settles (stable : Prop) (R : Record) (P : Setup → Prop) : Prop :=
  ∀ w, compatible stable R w → P w

def recognized (stable : Prop) (R : Record) := settles stable R responsible

theorem real_case (stable : Prop) (R : Record) : compatible stable R actual :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem sound (stable : Prop) (R : Record) (P : Setup → Prop)
    (h : settles stable R P) : P actual := h _ (real_case _ _)

/-- A report responds to the item directly. Its warrant requires present
    ability to defend the general inference and locate the occasion. -/
theorem condition_test (stable : Prop) (R : Record) :
    recognized stable R ↔ R light ∧ (R freshWhite ∨ (stable ∧ R pastWhite)) := by
  constructor
  · intro authority
    constructor
    · apply Classical.byContradiction
      intro missing
      have alt : compatible stable R ⟨false, false, false, true⟩ := by
        refine ⟨rfl, fun _ => rfl, ?_⟩
        intro k h
        cases k <;> first | rfl | exact False.elim (missing h)
      have bad := (authority _ alt).2
      cases bad
    · by_cases now : R freshWhite
      · exact .inl now
      right
      constructor
      · apply Classical.byContradiction
        intro shift
        have alt : compatible stable R ⟨false, true, true, true⟩ := by
          refine ⟨rfl, fun h => False.elim (shift h), ?_⟩
          intro k h
          cases k <;> first | rfl | exact False.elim (now h)
        have bad := (reliable_iff _).mp (authority _ alt).1
        cases bad
      · apply Classical.byContradiction
        intro thenMissing
        have alt : compatible stable R ⟨true, true, true, true⟩ := by
          refine ⟨rfl, fun _ => rfl, ?_⟩
          intro k h
          cases k <;> first | rfl | exact False.elim (now h) | exact False.elim (thenMissing h)
        have bad := (reliable_iff _).mp (authority _ alt).1
        cases bad
  · rintro ⟨lit, now | ⟨fixed, thenGood⟩⟩ w ⟨_, same, seen⟩
    · exact ⟨(reliable_iff w).mpr (by simpa [reading, actual, reports] using seen _ now),
        seen _ lit⟩
    · refine ⟨(reliable_iff w).mpr ?_, seen _ lit⟩
      rw [← same fixed]
      simpa [reading, actual, reports] using seen _ thenGood

theorem green_from_indicator {stable : Prop} {R : Record} (h : recognized stable R) :
    settles stable R (fun w => w.green = true) :=
  fun w ok => indicator (h w ok) ok.1

/-- Even certainty about this item can come by another route.
    In the absence of the label, the two conditions are indispensable. -/
theorem object_test (stable : Prop) (R : Record) :
    settles stable R (fun w => w.green = true) ↔ R label ∨ recognized stable R := by
  constructor
  · intro knows
    by_cases ticket : R label
    · exact .inl ticket
    right
    intro w ok
    apply Classical.byContradiction
    intro bad
    let alt := { w with green := false }
    have also : compatible stable R alt := by
      refine ⟨?_, ok.2.1, ?_⟩
      · by_cases faulty : w.fault = true
        · simp [alt, token, reports, faulty, actual]
        have safe := (reliable_iff w).mpr (Bool.eq_false_iff.mpr faulty)
        have dark : w.neutral ≠ true := fun h => bad ⟨safe, h⟩
        simp [alt, token, reports, Bool.eq_false_iff.mpr dark, actual]
      · intro k h
        have eq : reading alt k = reading w k := by
          cases k <;> first | rfl | exact False.elim (ticket h)
        exact eq.trans (ok.2.2 k h)
    have impossible : false = true := knows _ also
    cases impossible
  · rintro (ticket | entitled)
    · exact fun w ok => ok.2.2 label ticket
    · exact green_from_indicator entitled

/-- In this response family there are no false negatives under neutral
light. A global biconditional, ruling out every positive token in
nonstandard conditions, would be strictly stronger. -/
theorem range_of_law (w : Setup) :
    (law w ↔ ∀ s, reports w.fault true s = s) ∧
    ¬ (∀ lightOn s, reports w.fault lightOn s = (lightOn && s)) := by
  constructor
  · rw [reliable_iff]
    constructor
    · intro h s
      simp [reports, h]
    · intro h
      simpa [reports] using h false
  · intro h
    have no := h false false
    simp [reports] at no

/-- Knowing the general fact in §37 leaves the applicability of that
fact to the present report open. -/
theorem law_without_application (stable : Prop) :
    let control : Record := fun k => k = freshWhite
    settles stable control law ∧ ¬ recognized stable control ∧
      ¬ settles stable control (fun w => w.green = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w h
    apply (reliable_iff w).mpr
    simpa [reading, reports, actual] using h.2.2 freshWhite rfl
  · simp [condition_test]
  · simp [object_test, condition_test]

def thermometer (w : Setup) := token w = true ∧ responsible w

def entitled (stable : Prop) (R : Record) := token actual = true ∧ recognized stable R

def instrument : Record := fun _ => False
def trained : Record := fun k => k = pastWhite ∨ k = light

theorem identical_reports :
    thermometer actual ∧ entitled True trained ∧ ¬ entitled True instrument ∧
    ¬ entitled False trained := by
  unfold thermometer entitled
  simp [actual, token, reports, responsible, reliable_iff, condition_test, trained, instrument]

theorem no_output_test :
    ¬ ∃ classify : (Bool → Bool → Bool) → Record → Prop,
      (∀ d R S, classify d R ↔ classify d S) ∧
      (∀ R, classify (reports actual.fault) R ↔ entitled True R) := by
  rintro ⟨check, ignores, right⟩
  have trainedYes := (right trained).mpr identical_reports.2.1
  exact identical_reports.2.2.1 ((right instrument).mp ((ignores _ _ _).mp trainedYes))

theorem label_only :
    let R : Record := fun k => k = label
    settles True R (fun w => w.green = true) ∧ ¬ entitled True R := by
  simp [object_test, entitled, condition_test]

theorem positive_only :
    ¬ recognized True (fun k => k = pastGreen ∨ k = light) := by
  simp [condition_test]

/- Section 37. The tests were made on occasions 0 and 1. At n their
   results can be cited only if those occasions have already passed. -/
def remembered (n : Nat) : Record := fun k =>
  (k = pastWhite ∧ 0 < n) ∨ (k = light ∧ 1 < n)

theorem first_warrant (n : Nat) : entitled True (remembered n) ↔ 2 ≤ n := by
  simp [entitled, token, reports, actual, condition_test, remembered]
  omega

theorem no_prior_knowledge {E : Type} (knows : Nat → E → Prop)
    (requires : ∀ n e, knows n e → ∃ m f, m < n ∧ knows m f) :
    ∀ n e, ¬ knows n e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e claim
    obtain ⟨m, f, lt, earlier⟩ := requires n e claim
    exact ih m lt f earlier

theorem memory_control :
    entitled True (remembered 2) ∧
    (∀ n, n < 2 → ¬ entitled True (remembered n)) ∧
    ¬ entitled False (remembered 2) := by
  refine ⟨(first_warrant _).mpr (by decide), ?_, ?_⟩
  · intro n lt h
    exact Nat.not_le_of_lt lt ((first_warrant n).mp h)
  · simp [entitled, condition_test, remembered]

end Reconstruction

end Philosophy.Arguments.TheGiven
end
