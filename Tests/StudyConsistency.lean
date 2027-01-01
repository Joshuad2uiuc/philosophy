module

import Philosophy.Logic.Studies.Consistency

namespace StudyConsistencyTests
open Philosophy.Logic.Bilateral
open Philosophy.Logic.Studies.Consistency

-- Even a contradictory report does not entail its own consistency.
example : ¬ follows (both (.atom true) (.neg (.atom true))) (.circle (.atom true)) := by
  intro h
  apply alarm.1
  intro v m
  exact gentle_explosion (Γ := fun a => both (.atom true) (.neg (.atom true)) a ∨
      a = .circle (.atom true)) (.inl (.inl rfl)) (.inl (.inr rfl)) (.inr rfl) _ v
    ⟨m.1, by
      rintro p (hp | rfl)
      · exact m.2 p hp
      · exact h v m⟩

-- The operator itself always has exactly one sign.
example (p : Sentence Bool) : follows (fun _ => False) p.circle.circle := by
  intro v _
  exact (circle_iff ..).mpr (((bivalent_iff _).mp
    (show Bivalent (value v p.circle) from rfl)).2)

open Philosophy.Examples.Paradox.Parcel in
example : designated corrected (embed south) ∧ ¬ designated corrected (embed south).circle := by
  have yes := parcel.2.2.1 corrected parcel.2.2.2.1
  exact ⟨yes, fun c => (circle_iff ..).mp c ⟨yes, parcel.2.2.2.2⟩⟩

-- Classical recovery can prove the signal, yet the consistency of power
-- is a new-language conclusion that fails for the same checked reports.
example : follows (checked Sensor.reports Sensor.reports) (embed Sensor.signal) ∧
    ¬ follows (checked Sensor.reports Sensor.reports) (embed Sensor.power).circle :=
  ⟨Sensor.consensus.1, fun h =>
    Sensor.consensus.2.2.1 (h Sensor.noisy Sensor.consensus.2.1)⟩

example : ¬ Entails LP Sensor.reports Sensor.signal := by
  intro h
  apply Sensor.consensus.2.2.2
  intro v m
  exact (designated_embed ..).mpr (h v ((checked_iff ..).mp m).1)

end StudyConsistencyTests
