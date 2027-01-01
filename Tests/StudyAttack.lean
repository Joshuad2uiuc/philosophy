module

import Philosophy.Logic.Studies.Attack

namespace Philosophy.Tests.StudyAttack

open Philosophy.Logic.Studies.Attack

open Lamp Lamp.Argument in
example : Skeptical (attacks true) red :=
  fun _ h => grounded_preferred h red reinstatement.2.2.2.2.1

open Road Road.Argument in
example : ¬ Skeptical attacks slide ∧ ¬ Skeptical attacks flood := by
  constructor
  · exact fun h => rival_accounts.2.2.2.1 ⟨slide, .inl rfl, h⟩
  · exact fun h => rival_accounts.2.2.2.1 ⟨flood, .inr rfl, h⟩

open Road Road.Argument in
example : CommonReason attacks (fun x => x = detour) :=
  ⟨detour, rfl, rival_accounts.2.2.2.2.1⟩

open Cycle Cycle.Argument in
example : ¬ Credulous (attacks true) c ∧ Credulous (attacks false) c := by
  constructor
  · rintro ⟨s, h, inside⟩
    exact Argument.noConfusion (only_independent h.1 c inside)
  · exact ⟨alternating, stable_preferred break_cycle.2.2.2, nofun⟩

end Philosophy.Tests.StudyAttack
