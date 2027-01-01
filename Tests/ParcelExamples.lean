module

import Philosophy.Examples.Parcel

namespace ParcelExamples
open Philosophy.Examples.Parcel
open Philosophy.Examples.Paradox.Parcel (reports)
open Philosophy.Logic.Bilateral
open Philosophy.Logic.Studies.Degrees (K3)

theorem live : Satisfiable Bivalent reports ∧ Satisfiable LP reports ∧
    Satisfiable K3 reports ∧ Satisfiable FDE reports := by
  refine ⟨feasible ⟨rfl,rfl⟩,feasible ⟨.inl rfl,.inr rfl⟩,
    feasible ?_,feasible ⟨trivial,trivial⟩⟩
  unfold Ordinary K3 Evidence.Consistent
  decide

example : Settled Bivalent ∧ Located Bivalent := classical_answers
example : Settled LP ∧ ¬Located LP := lp_answers
example : ¬Settled K3 ∧ Located K3 := k3_answers
example : ¬Settled FDE ∧ ¬Located FDE := fde_answers

/-- A client can recover the admission rule just from the two answers. -/
example {D : Evidence → Prop} (d : Ordinary D) (a : Settled D) (b : ¬Located D) :
    D = LP :=
  (identify d ⟨.inl rfl,.inr rfl⟩).mpr
    ⟨iff_of_true a lp_answers.1,iff_of_false b lp_answers.2⟩

/-- Drop the ordinary-values assumption. The empty restriction answers both
questions affirmatively, but no valuation satisfies the reports. -/
example : Settled (fun _ => False) ∧ Located (fun _ => False) ∧
    ¬Satisfiable (fun _ => False) reports := by
  refine ⟨gap_test.mpr id, fun _ m => (m.admissible .north).elim, ?_⟩
  rintro ⟨_, m⟩
  exact m.admissible .north

end ParcelExamples
