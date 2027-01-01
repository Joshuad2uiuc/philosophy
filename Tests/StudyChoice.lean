module

import Philosophy.Logic.Studies.Choice

namespace StudyChoiceTests
open Philosophy.Logic.Studies.Choice

example : Duty.overall Fin.val Duty.tells :=
  Duty.deontic_detachment Duty.neighbors.1 Duty.neighbors.2.1

example : ¬ Duty.mixed (Duty.best Fin.val Duty.goes) Duty.goes Duty.tells 2 :=
  fun h => ((Duty.mixed_iff_empty _ _ _ _).mp h).2 ⟨0,Duty.neighbors.2.2.2.2.1⟩

example : Duty.mixed (fun _ => False) Duty.goes Duty.tells 2 :=
  (Duty.mixed_iff_empty _ _ _ _).mpr ⟨Duty.neighbors.2.2.2.1, fun h => h.elim fun _ hw => hw⟩

example : Preference.covers Preference.improves Preference.premium Preference.standard := by
  intro v hv
  obtain ⟨u,hu,win,_⟩ := Preference.two_tracks.1.2 v hv
  exact ⟨u,hu,win⟩

example : Preference.covers (fun x y : Nat => y < x) (fun n => n = 1 ∨ n = 5) (fun n => n = 2) := by
  refine Preference.covers_trans (better := fun x y : Nat => y < x) (q := fun n => n = 3)
    (fun _ _ _ a b => Nat.lt_trans b a) Preference.variable_score.1 ?_
  rintro v rfl
  exact ⟨3,rfl,by decide⟩

end StudyChoiceTests
