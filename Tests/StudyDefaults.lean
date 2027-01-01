module

import Philosophy.Logic.Studies.Defaults

namespace Philosophy.Tests.StudyDefaults

open Philosophy.Logic.Studies.Defaults
open Delivery in
example (x : Run) :
    Best preferred (fun w => True ∧ punctual w) x ↔ Best preferred (fun _ => True) x :=
  cumulative smooth evening_evidence.1 x

open Delivery in
example : ¬ Normally preferred afterWork punctual :=
  fun h => h .late evening_evidence.2.2.2.1 rfl

open Commute in
example : ¬ Normally (Ranked score) stoppage onTime :=
  disrupted_service.2.2.1

open Door in
example : ¬ Best free inertia ⟨false, true⟩ ∧ Best frozen inertia ⟨false, true⟩ :=
  ⟨fun h => Bool.noConfusion (frame_choice.2.1 _ h), frame_choice.2.2.1⟩

open Lamps in
example : Best subsetOrder dark blown ∧ ¬ Best (Ranked count) dark blown :=
  ⟨two_lamps.2.1, fun h => h.2 outage two_lamps.1.1 (by unfold Ranked; decide)⟩

end Philosophy.Tests.StudyDefaults
