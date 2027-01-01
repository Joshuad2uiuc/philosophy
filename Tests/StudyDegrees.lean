module

import Philosophy.Logic.Studies.Degrees

namespace Tests.StudyDegrees

open Philosophy.Logic.Bilateral Philosophy.Logic.Studies.Degrees

example : ¬Valid K3 (Partial.passes.disj Partial.passes.neg) :=
  Partial.filter.2.2

example : Entails K3 Alarm.reports Alarm.siren ∧ ¬Entails LP Alarm.reports Alarm.siren :=
  ⟨Alarm.siren_required.2.1, Alarm.siren_required.2.2.1⟩

open Fuzzy Family

example : high.val ≤ (implies lukasiewicz high half).val ∧
    ¬high.val ≤ (implies product high half).val := by
  rw [(comfort half).1, (comfort half).2.2]
  simp only [half]
  grind

example (scores : Nat → Grade) (h : scores 0 = top)
    (steps : ∀ i, high.val ≤ (implies godel (scores i) (scores (i+1))).val) :
    3/4 ≤ (scores 4).val := by
  have b := chain_bound godel high scores h steps 4
  rw [four_steps.2.1] at b
  exact b

example : (∀ i, high.val ≤ (implies lukasiewicz (floorAfter lukasiewicz high i)
    (floorAfter lukasiewicz high (i+1))).val) ∧ (floorAfter lukasiewicz high 4).val = 0 :=
  ⟨tight _ _, four_steps.1⟩

end Tests.StudyDegrees
