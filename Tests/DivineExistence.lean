module

import Philosophy.Arguments.DivineExistence.All

namespace Philosophy.Tests.DivineExistence
open Philosophy.Arguments.DivineExistence

-- Understanding alone need not yield even a maximal content.
example : Anselm.ascending.understands ∧ ¬∃ c, Anselm.Maximal Anselm.ascending c := by
  obtain ⟨heard, _, _, _, _, _, noTop⟩ := Anselm.countermodel_without_grasp
  exact ⟨heard, noTop⟩

-- The model realizes the stronger common-bearer conclusion.
example : ∃ x, ∀ w, Fifth.exemplifies Fifth.inhabited x w := by
  obtain ⟨meaning, supreme, perfect, clear, possible, essential, _⟩ := Fifth.joint_model
  exact Fifth.common_bearer _ meaning supreme perfect clear possible essential

example : ¬Fifth.actualInstance Fifth.changing := by
  obtain ⟨_, _, _, _, _, _, _, fails, _⟩ := Fifth.countermodel_without_essence
  exact fails

-- Possible pairs in one fixed frame need not have a joint bearer.
example : Leibniz.pairwise Leibniz.triple ∧
    ¬Leibniz.compatible Leibniz.triple (Leibniz.perfection Leibniz.triple) := by
  obtain ⟨pairs, _, _, _, _, fails, _⟩ := Leibniz.pairwise_without_joint_possibility
  exact ⟨pairs, fails⟩

-- Instantiate the proposition-level scheme with a concrete history.
example : Kalam.Caused Kalam.started .world :=
  Lineage.causation_from_beginning
    (Kalam.endless_past_of_no_beginning Kalam.started_observations)
    Kalam.started_no_endless_past (Kalam.started_causal_rule .world)

example : Kalam.CausalRule Kalam.unbounded ∧ ¬Kalam.Caused Kalam.unbounded .world := by
  obtain ⟨_, rule, _, _, uncaused⟩ := Kalam.unbounded_countermodel
  exact ⟨rule, uncaused⟩

end Philosophy.Tests.DivineExistence
