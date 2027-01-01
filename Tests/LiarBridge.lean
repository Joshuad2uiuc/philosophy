module

import Philosophy.Connections.Liar

namespace LiarBridgeTests

open Philosophy.Arguments.Liar.Reconstruction
open Philosophy.Connections.Liar
open Philosophy.Logic.Bilateral (Evidence Holds Admissible)

/- In this graph the same Bool can denote a fact or a name. Fact true
remains true only. Name true denotes a Liar. -/
example : ∃ ρ, Solution id dialogue ρ ∧ ρ (.inl true) = Evidence.trueOnly ∧
    ρ (.inr true) = Evidence.glut ∧ ¬Holds ρ (flatten (.fact false)) := by
  obtain ⟨ρ, s⟩ := solution_exists id dialogue
  refine ⟨ρ, s, s.1 true, liar_value id dialogue s rfl, ?_⟩
  change ¬(ρ (.inl false)).positive = true
  rw [s.1 false]
  exact Bool.false_ne_true

/- The other name is a truth-teller. The graph permits distinct LP choices. -/
example : ∃ v w, Solution id dialogue v ∧ Solution id dialogue w ∧
    v (.inr false) = Evidence.trueOnly ∧ w (.inr false) = Evidence.glut := by
  obtain ⟨v, a, _, b⟩ := truth_teller pos (.inl trivial)
  obtain ⟨w, c, _, d⟩ := truth_teller glut (.inl trivial)
  refine ⟨_, _, (lp_iff id dialogue v).mp a, (lp_iff id dialogue w).mp c, ?_, ?_⟩
  · change bits (v false) = _
    simp [b, bits, pos, Evidence.trueOnly]
  change bits (w false) = _
  simp [d, bits, glut, Evidence.glut]

example : (∃ ρ, Agrees id ρ ∧ Equations dialogue ρ ∧ ρ (.inr true) = Evidence.gap) ∧
    ¬∃ ρ, Solution id dialogue ρ ∧ ρ (.inr true) = Evidence.gap := by
  refine ⟨(liar_extension_iff id dialogue rfl _).mpr rfl, ?_⟩
  rintro ⟨ρ, s, e⟩
  have k := (liar_value id dialogue s (i := true) rfl).symm.trans e
  exact Bool.false_ne_true (congrArg Evidence.positive k.symm)

/- Equality is required even when both implications have positive support. -/
example : (∃ ρ, Solution Empty.elim Alias.graph ρ ∧ Holds ρ (Alias.name false)) ∧
    (∀ ρ, Solution Empty.elim Alias.graph ρ →
      Holds ρ (Alias.name false) → Holds ρ (Alias.name true)) ∧
    (∃ ρ, Agrees Empty.elim ρ ∧ Admissible Philosophy.Logic.Bilateral.LP ρ ∧
      MaterialLinks Alias.graph ρ ∧ Holds ρ (Alias.name false) ∧ ¬Holds ρ (Alias.name true)) := by
  obtain ⟨ρ, s, h, _⟩ := Alias.supported
  obtain ⟨a, d, links, _, yes, no⟩ := Alias.material_obstruction
  exact ⟨⟨ρ, s, h⟩, fun _ => Alias.transfer, ⟨_, a, d, links, yes, no⟩⟩

/- The rich graph supplies an actual Curry name for the false fact. -/
example : Deriv (rich (A := Bool)) true [] (.fact false) ∧
    ¬Deriv (rich (A := Bool)) false [] (.fact false) := by
  have t := curry_countermodel id rich (diagonal (.fact false)) rfl
  obtain ⟨ρ, s, model⟩ := t.2
  exact ⟨t.1, fun h => model.fails (derivation_sound id rich s h (by simp))⟩

end LiarBridgeTests
