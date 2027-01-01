module

import Philosophy.Logic.Studies.Discussion

namespace Philosophy.Tests.StudyDiscussion

open Philosophy.Logic.Studies.Discussion Cluster Alarm

-- Both sides can be present in a discussive conjunction.
example : Said (Together (fun w : Bool => w = true) (fun w => w ≠ true)) :=
  (discussive_adjunction _ _).mpr ⟨divided.1, divided.2.1⟩

-- Both premises can come from distinct participants.
example : Said (fun w : Bool => w = false) :=
  detach (p := fun w => w = true) ⟨true, rfl⟩ ⟨false, fun _ => rfl⟩

-- The same bit assignment makes outage and alarm true. Weak consequence
-- still fails for this conjunction because no consistent fragment entails it.
example : (∃ s, ringing s ∧ s.online = false) ∧
    ¬ Weak reports (fun s => ringing s ∧ s.online = false) :=
  ⟨⟨⟨false, false, true, false⟩, rfl, rfl⟩, no_crossing.2.2⟩

example : Forces reports ringing ∧ ¬ Inevitable reports ringing :=
  ⟨forced_alarm, outage_alternative.2⟩

example : Weak reports (fun s => ringing s ∧ wet s) ∧
    ¬ Forces reports (fun s => ringing s ∧ wet s) :=
  ⟨alarm_and_rain, separated_weather.2⟩

end Philosophy.Tests.StudyDiscussion
