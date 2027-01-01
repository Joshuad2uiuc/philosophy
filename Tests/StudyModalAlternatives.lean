module

import Philosophy.Logic.Studies.ModalAlternatives

open Philosophy.Logic.Studies.ModalAlternatives

-- The two smoke reports can be jointly true but no available report
-- refines both. This uses the converse of the distribution criterion.
example : ¬Evidence.Refines Evidence.alarms :=
  fun h => Evidence.alarm.2.2.2.2.1 ((Evidence.distribution_iff _).mpr h)

-- Making the second point blind leaves the ordinary observer looking
-- at an inadmissible endpoint for the necessitation rule.
open Worlds
example : ¬(∀ p, valid (pair .blind) p → valid (pair .blind) (.box p)) := by
  intro h
  have noOpen := (one_box_only (.atom 3)).1
  have e := (necessitation_iff noOpen).mp h false true rfl trivial
  contradiction
