module

import Philosophy.Examples.Reasons

namespace Philosophy.Tests.ReasonsExamples
open Philosophy.Logic.Reasons Signed Formula
open Philosophy.Examples.Reasons

section Strike
open Match StrikeFact

-- Neither report, soaking alone, drying alone, then the full history.
example :
    Derives base {right forecast} ∧
    ¬ Derives base {right forecast, left (atom soaked)} ∧
    Derives base {right forecast, left (atom dried)} ∧
    Derives base {right forecast, left (atom soaked), left (atom dried)} := by
  obtain ⟨ordinary, wet, restored⟩ := defeat_and_recovery
  refine ⟨ordinary, wet, ?_, restored⟩
  simpa [history, liftBase, literal] using (forecast_iff false true).mpr (.inl rfl)

-- Failure to predict ignition does not by itself predict nonignition.
example :
    ¬ Derives base {right (neg (atom lights)), left (atom struck), left (atom soaked)} := by
  have missing : ¬ base {left lights, left struck, left soaked} := by
    simp [base, Overlap, swapSide]
    decide
  have refute := mt (verdicts base {left struck, left soaked} lights).2.mp missing
  simpa [liftBase, literal] using refute

end Strike

section Circulation
open Library Record Stage

example :
    let positive := fun t => Derives base (insert (right (atom onShelf)) (liftBase (evidence t)))
    let negative := fun t => Derives base (insert (right (neg (atom onShelf))) (liftBase (evidence t)))
    (¬ positive catalogue ∧ ¬ negative catalogue) ∧
    (¬ positive loan ∧ negative loan) ∧
    (positive back ∧ ¬ negative back) := by
  simp [(shelf_iff _).1, (shelf_iff _).2]

-- The checkout by itself is insufficient in this table.
example : ¬ Derives base {right (neg (atom onShelf)), left (atom checkout)} := by
  have missing : ¬ base {left onShelf, left checkout} := by
    simp [base, Overlap, swapSide]
    decide
  simpa [liftBase, literal] using mt (verdicts base {left checkout} onShelf).2.mp missing

end Circulation

section StageMotor
open Curtain Signal Controller

-- Pending documentation and a known interlock both block the disjunction.
-- They differ on what follows when both buttons are actually pressed.
example :
    let stopped := fun panel =>
      Derives (base panel) (insert (right (neg (atom moving))) (liftBase bothButtons))
    (¬ runs (base interlock) ∧ stopped interlock) ∧
    (¬ runs (base undocumented) ∧ ¬ stopped undocumented) ∧
    (runs (base priority) ∧ ¬ stopped priority) := by
  simp [(panel_iff _).1, (panel_iff _).2]

-- Hold both single-button rows fixed and vary only joint support.
example (I : Base Signal)
    (up : I {left raiseButton, left power, right moving})
    (down : I {left lowerButton, left power, right moving}) :
    runs I ↔ I (insert (right moving) bothButtons) := by
  simp [three_cases, up, down]

example (I : Base Signal) (up : ¬ I {left raiseButton, left power, right moving}) :
    ¬ runs I := fun h => up ((three_cases I).mp h).1

end StageMotor
end Philosophy.Tests.ReasonsExamples
