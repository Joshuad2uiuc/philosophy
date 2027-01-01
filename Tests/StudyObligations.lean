module

import Philosophy.Logic.Studies.Obligations

namespace Tests.StudyObligations
open Philosophy.Logic.Studies.Obligations Policy Rome

example : (debate burley actual worlds inRome [bridge inRome bishop, bishop]).answers =
    [true, true] := order_matters.1

example : (debate swyneshed actual worlds (fun w => inRome w || bishop w)
    [(fun w => inRome w || bishop w), inRome, bishop]).remaining = [] :=
  denied_disjuncts.2.2.2

example : ¬ ∃ qs, ∀ w ∈ (debate burley actual worlds inRome qs).remaining,
    inRome w = false := by
  have limit := forceable_iff actual worlds inRome (fun w => !(inRome w)) (by decide) rfl
  rintro ⟨qs, h⟩
  obtain ⟨x, _, yes, no⟩ := limit.mp ⟨qs, fun w hw => by simp [h w hw]⟩
  simp [yes] at no

example : ∃ qs, ∀ w ∈ (debate burley actual worlds inRome qs).remaining,
    bishop w = true :=
  (forceable_iff actual worlds inRome bishop (by decide) rfl).mpr
    ⟨(true, true), by decide, rfl, rfl⟩

example (qs : List (Claim Situation)) :
    ∃ w ∈ worlds, inRome w = true ∧
      qs.map (fun q => q w) = (debate burley actual worlds inRome qs).answers :=
  burley_consistent actual worlds inRome (by decide) qs

example (q : Claim Situation) :
    let basis := worlds.filter inRome
    let a := reply actual basis q
    (debate swyneshed actual worlds inRome [q, fun w => !(q w)]).answers = [a, !a] := by
  simp [debate, swyneshed_answers, reply_opposite]

end Tests.StudyObligations
