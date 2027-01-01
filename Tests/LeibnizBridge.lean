module

import Philosophy.Critiques.Ontological.LeibnizBridge

namespace Philosophy.Tests.LeibnizBridge

open Philosophy.Arguments.DivineExistence
open Philosophy.Critiques.Ontological.LeibnizBridge

example : Fifth.actualInstance exactIdea := by
  obtain ⟨_, _, _, _, _, _, x, all⟩ := success
  exact ⟨x, all exactIdea.actual⟩

example : Fifth.supreme extraIdea ∧ ¬Fifth.realization extraIdea := by
  obtain ⟨_, _, rest, _, _, _, _, fails, _⟩ := extra_feature
  exact ⟨rest.2.1, fails⟩

/-- Even an exact feature list will not turn pairwise consistency into
a joint instance. The preexisting triple excludes each candidate once. -/
example :
    let l := Leibniz.triple
    let d := reading l (Leibniz.perfection l)
    Agreement l d ∧ covered l d ∧ remaining d ∧ Leibniz.noOpposedPositives l ∧
      Leibniz.pairwise l ∧ ¬Fifth.realization d := by
  intro l d
  have same : Agreement l d := reading_agrees l _
  obtain ⟨pairs, pos, perfect, _, _, incompatible, _⟩ := Leibniz.pairwise_without_joint_possibility
  refine ⟨same, fun _ h => h, ?_, pos, pairs, ?_⟩
  · refine ⟨fun x _ => ⟨fun _ _ => trivial, fun _ => ?_⟩, fun _ h => h, perfect,
      trivial, fun _ w hw v _ => ?_⟩
    · change (none : Option Leibniz.Color) ≠ some x
      intro h
      cases h
    · cases w
      cases v
      exact hw
  · intro real
    obtain ⟨w, x, h⟩ := real trivial
    exact incompatible ⟨w, x, (bearer_iff l d same w x).mpr h⟩

/-- Ordinary presence can realize the description at a possible world.
It fails the Cartesian meaning of necessary existence. -/
example :
    let l := Leibniz.exampleFrame false
    let d := reading l (Leibniz.perfection l)
    Fifth.realization d ∧ ¬Fifth.semantics d ∧ ¬Fifth.actualInstance d := by
  obtain ⟨_, _, _, _, _, _, _, _, real, _, meaning, no⟩ := ordinary_presence
  exact ⟨real, meaning, no⟩

/-- The restricted test is an instance of the original universal test. -/
example : Leibniz.compatible frame (Leibniz.perfection frame) := by
  obtain ⟨_, _, _, test, positive, _⟩ := success
  exact (full_list_iff frame positive).mp (test _)

/-- A model satisfying the pairwise checks still fails the family test. -/
example : ¬∀ s, (∀ q, s q → Leibniz.perfection Leibniz.triple q) →
    detects Leibniz.triple s := by
  obtain ⟨_, pos, _, _, _, no, _⟩ := Leibniz.pairwise_without_joint_possibility
  exact fun test => no ((perfection_families_iff _ pos).mp test)

/-- Once compatibility supplies a witness, the clarity flag does no
further work in producing that witness. Test the existential itself. -/
example :
    let d := { exactIdea with clear := False }
    ¬d.clear ∧ ∃ w x, Fifth.exemplifies d x w := by
  intro d
  obtain ⟨same, cover, _, test, pos, _⟩ := success
  exact ⟨fun h => h, possible_instance frame d ⟨same.presence, same.possession⟩ cover
    (Leibniz.joint_possibility frame test pos _ (fun _ h => h))⟩

end Philosophy.Tests.LeibnizBridge
