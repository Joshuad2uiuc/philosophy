module

import Philosophy.Logic.Studies.Channels

namespace Philosophy.Tests.StudyChannels
open Philosophy.Logic.Studies.Channels

open Parcels in
example : ∀ x y, Connected scanner storage x y → scans.has x () → crates.has y () :=
  (constraint_iff scanner storage () ()).mp cooling

open Parcels in
example : ¬ Connected scanner storage 0 0 :=
  fun h => matching_crates.2.2.2.1 (signal cooling h rfl)

open Sensors Sensors.Label in
example : Constraint (bench first) alarm high ∧ ¬ Constraint (bench extended) alarm high :=
  ⟨missing_fault.2.1, sufficient_sample.2.2.1⟩

open Sensors Sensors.Label in
example : Constraint (bench extended) high alarm := by
  apply preserve (check extended) (a := high) (b := alarm)
  change ∀ x : Reading, observed x high → observed x alarm
  rintro x (rfl | rfl) <;> exact nofun

end Philosophy.Tests.StudyChannels
