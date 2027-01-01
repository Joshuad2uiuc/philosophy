module

import Philosophy.Logic.Studies.Norms

namespace Tests.StudyNorms
open Philosophy.Logic.Studies.Norms
open Formula Attitude Alarm

/-- If every permissible profile retains the sensor report and the rule,
the wide principle does require belief in the sounding of the alarm. -/
example (m : Assessment Signal)
    (keep : Ought m (fun b => Accepts b reasons))
    (wide : Wide m reasons (atom .alarm)) :
    Ought m (fun b => b (atom .alarm) = accept) :=
  detachment (modus_ponens _ _) wide keep

/-- The missing hypothesis can really fail in the review case. -/
example : ¬Ought review (fun b => Accepts b reasons) := by
  obtain ⟨valid,_,_,_,wide,_,free⟩ := withdrawal
  exact fun keep => free (detachment valid wide keep)

/-- Reversing the alarm rule is an evidential mistake that this logic
alone cannot turn into a requirement to accept a sensor report. -/
example : ¬Entails [atom Signal.alarm, imp (atom .sensor) (atom .alarm)] (atom .sensor) := by
  intro h
  let v : Signal → Bool := fun | .sensor => false | .alarm => true
  exact Bool.noConfusion (h v (by simp [truth,v]))

end Tests.StudyNorms
