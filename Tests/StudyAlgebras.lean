module

import Philosophy.Logic.Studies.Algebras

namespace StudyAlgebrasTests
open Philosophy.Logic.Studies.Algebras
open Formula

/-- Negation still cannot see the tag when nested behind either binary slot. -/
example : leibniz tagged (false, true) (false, false) ∧
    ¬ leibniz inspected (true, false) (true, true) :=
  ⟨(tag_kernel ..).mpr rfl, visible_tag.2.2.2⟩

/-- A tagged matrix can inherit the binary projection from its reduction. -/
example : entails tagged (fun f => f = combine (atom 0) (atom 1)) (atom 0) :=
  (tag_removal ..).mpr projection_lost.1

/-- Exercise the component criterion on a concrete, satisfiable premise. -/
example : ¬ entails classicalOr (fun f => f = combine (atom 0) (atom 1)) (atom 0) := by
  intro h
  obtain ⟨v, hv⟩ := projection_lost.2.1
  obtain ⟨hl, hr⟩ := (accepts_pair ..).mp hv
  exact projection_lost.2.2
    ((common_consequence _ _ _ _ ⟨_, hl⟩ ⟨_, hr⟩).mpr ⟨projection_lost.1, h⟩)

example : entails (pair classicalAnd classicalOr)
    (two (neg (atom 3)) (atom 5)) (combine (neg (atom 3)) (atom 5)) :=
  paired_introduction _ _

example : entails (pair classicalAnd inspected)
    (two (atom 0) (neg (atom 0))) (atom 1) :=
  blocked_countermodel.2.2.2

end StudyAlgebrasTests
