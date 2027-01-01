module

import Philosophy.Logic.Studies.Argumentation

namespace Tests.StudyArgumentation
open Philosophy.Logic.Studies.Argumentation
open Letter Year FieldOfStudy

example : ¬supports { handwriting with expertise := (· = authorship) } [postmark] := by
  intro h
  have e : dating = authorship := h.1.2.1
  cases e

example : ¬supports { handwriting with evidence := False } [] :=
  fun h => h.1.2.2.2.1

example : supports handwriting [watermark, early] := by
  apply from_assertion
  exact ⟨endorsed, y1892, .inr rfl, by simp [agrees, watermark, early]⟩

example : ¬supports handwriting [(· = y1912), postmark] := by
  apply (defeat_iff attribution.1 _).mpr
  intro y h _ e
  subst y
  simp [handwriting, early] at h

end Tests.StudyArgumentation
