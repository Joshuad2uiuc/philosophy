module

import Philosophy.Logic.Studies.Outputs

namespace StudyOutputsTests
open Philosophy.Logic.Studies.Outputs
open Fire

example : out₁ rules smoke alarm ∧ ¬ out₄ rules smoke smoke :=
  ⟨(trigger false false).1, (trigger true true).2⟩

example : out₂ rules warning alarm ∧ ¬ out₃ rules warning alarm :=
  ⟨(disjunction false).1, (disjunction true).2⟩

example : out₃ rules smoke call ∧ ¬ out₂ rules smoke call :=
  ⟨(escalation false).1, (escalation true).2⟩

/-- Combining the two rules gives a duty to call on a disjunctive warning. -/
example : out₄ rules warning call :=
  chain (disjunction true).1 (by simp [rules])

/-- A different code requires the original smoke report as well as
the alarm to trigger the call. This uses full cumulative transitivity. -/
example :
    let g : Code Scene := [(smoke, alarm), (fun w => smoke w ∧ alarm w, call)]
    out₃ g smoke call := by
  intro g
  exact cumulative (p := alarm) (detach (by simp [g])) (detach (by simp [g]))

/-- An inconsistent input triggers all heads. The empty extension
prevents a vacuous inference of every unrelated output. -/
example : out₂ rules (fun _ => False) call ∧ ¬ out₂ rules (fun _ => False) smoke := by
  constructor
  · intro b sub _ _ _ hw
    exact (responses.mp hw).2.2 (fun w hb => (sub w hb).elim)
  · intro h
    exact Bool.noConfusion (h (fun _ => False) (fun _ hw => hw)
      (fun _ => Or.inl (fun _ hw => hw)) (fun e => Bool.noConfusion e)
      ⟨false, false, true, true⟩ (responses.mpr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩))

/-- With no norms the outputs are exactly valid claims. -/
example {W : Type} {a p : Claim W} : out₁ [] a p ↔ ∀ w, p w := by
  rw [simple_iff]
  simp [entails, heads]

end StudyOutputsTests
