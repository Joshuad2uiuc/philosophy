module

import Philosophy.Logic.Studies.Agency

/-! External checks of the two agency readings, omission and dependence. -/
namespace Tests.StudyAgency
open Philosophy.Logic.Studies.Agency

open Depot in
example : Chellas History.east routed ⟨true, true⟩ ∧
    ¬ Deliberative History.east routed ⟨true, true⟩ :=
  (route_choice true).2.2.2

open Gate in
example : Refrains History.manual (opens true) ⟨false, true⟩ ∧
    ¬ Refrains History.manual (opens false) ⟨false, true⟩ :=
  ⟨(timer_release true).2.2.2.mpr rfl,
    fun h => Bool.false_ne_true ((timer_release false).2.2.2.mp h)⟩

open Switches in
example : ¬ Independent (@History.west true) (@History.east true) := by
  intro independent
  exact no_control independent green _ ((interlock true).2.1.mpr rfl)

end Tests.StudyAgency
