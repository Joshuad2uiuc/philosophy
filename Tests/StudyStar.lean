module

import Philosophy.Logic.Studies.Star

namespace StudyStar
open Philosophy.Logic.Studies.Star
open Philosophy.Logic.Studies.Relevance

example (A B : Bool → Prop) (w : Bool) :
    arrow joined A B w ↔ Relevant.arrow Relevant.bits A B w :=
  functional_arrow A B Relevant.bits Bool.not (by decide) w

example : ¬Entails joined (conj p (neg joined p)) q := by
  obtain ⟨n, clash, noQ, _⟩ := conflicting_reports
  exact fun h => noQ (h false n clash)

example : ¬Entails joined (conj (disj (neg joined p) q) p) q := by
  obtain ⟨n, clash, noQ, _, mat, _⟩ := conflicting_reports
  exact fun h => noQ (h false n ⟨mat, clash.1⟩)

example (A B : Bool → Prop) :
    Entails joined (conj (arrow joined A B) A) B :=
  modus_ponens joined A B

example : ¬(∀ w, parity.link w w w) :=
  fun h => detachment_boundary.2.1 ((detachment_iff parity).mpr h q p)

example : ¬Reversal joined :=
  fun h => contraposition_boundary.2.1 ((contraposition_iff joined).mpr h p q)

example : Reversal parity :=
  (contraposition_iff parity).mp contraposition_boundary.2.2

end StudyStar
