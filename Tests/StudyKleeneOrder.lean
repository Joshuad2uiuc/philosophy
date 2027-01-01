module

import Philosophy.Logic.Studies.KleeneOrder

/-! Exercise the public order test, its two consequences and the FDE separation. -/
namespace Tests.StudyKleeneOrder

open Philosophy.Logic.Bilateral Philosophy.Logic.Studies.KleeneOrder
open Philosophy.Logic.Studies.KleeneOrder.Examples
open Philosophy.Logic.Studies.Degrees (K3)

example : Entails K3 (only (clash smoke)) (eitherWay alarm) ∧
    Entails LP (only (clash smoke)) (eitherWay alarm) ∧
    ¬ Entails FDE (only (clash smoke)) (eitherWay alarm) :=
  ⟨(intersection.mp split.1).1, (intersection.mp split.1).2, split.2.2.2⟩

example : ¬ KO (only drill) (eitherWay alarm) ∧ KO (only alarm) (eitherWay alarm) :=
  ⟨fun h => fallback.2.1 ((drop_iff ..).mpr h), (drop_iff ..).mp fallback.2.2⟩

example : ¬ KO (only (eitherWay alarm)) (eitherWay smoke) :=
  fun h => under_negation.2.2.1 (intersection.mp (contrapose h)).2

end Tests.StudyKleeneOrder
