module

import Philosophy.Logic.Studies.Conditionals

namespace StudyConditionalsTests
open Philosophy.Logic.Studies.Conditionals

example : ¬ would (closest Switch.tied) (fun v => ¬ Switch.pressed v) Switch.lit := by
  have unpressed : ¬ Switch.pressed 0 := fun h => h rfl
  exact fun h => (by decide : (0 : Nat) ≠ 1)
    ((at_center Switch.tie_break.2.1 unpressed Switch.lit).mp h)

example : eventual Switch.nearer Switch.pressed Switch.lit := by
  have smooth : limit Switch.nearer Switch.pressed := by
    simp only [limit, closest, noFarther, Switch.nearer, Switch.pressed]
    decide
  exact ((agreement_iff_limit _ _).mpr smooth _).mp Switch.blackout.1

example : ¬ (∀ b, would (closest Length.nearer) Length.longer b ↔
    eventual Length.nearer Length.longer b) :=
  fun h => Length.shrinking_excess.2.1 ((agreement_iff_limit _ _).mp h)

end StudyConditionalsTests
