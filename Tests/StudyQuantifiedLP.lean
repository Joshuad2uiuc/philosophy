module

import Philosophy.Logic.Studies.QuantifiedLP

namespace StudyQuantifiedLPTests
open Philosophy.Logic.Bilateral
open Philosophy.Logic.Studies.QuantifiedLP
open Inspections

-- Negation outside the existential requires a shared witness. Moving it
-- inside the second existential destroys the inference even in LP.
example :
    Follows FDE (fun f => f = pass.ex ∨ f = pass.ex.neg) (pass.conj pass.neg).ex ∧
    ¬Follows LP (fun f => f = pass.ex ∨ f = pass.neg.ex) (pass.conj pass.neg).ex := by
  refine ⟨common_witness FDE pass, ?_⟩
  intro h
  have lp : Permits LP split :=
    fun r x y => ((bivalent_iff _).mp (witnesses.1 r x y)).1
  exact witnesses.2.2.2.1 (h split lp (by rintro _ (rfl | rfl) <;> rfl))

-- In the model with a missing result neither quantifier alone has a gap.
example : LP (value (third .gap) pass.ex Fin.elim0) ∧
    LP (value (third .gap) pass.all Fin.elim0) ∧ ¬Permits LP (third .gap) := by
  refine ⟨.inl rfl, .inr rfl, ?_⟩
  exact fun ok => hidden.2.2.1 (lp_complete _ ok (fun _ h => h.elim))

open Membership Philosophy.Examples.Paradox.Russell

-- Full support for the existential claim still leaves an unrelated
-- universal claim unsupported in the original three-object model.
example : ¬Follows LP (fun p => p = claim) self.all := by
  intro h
  apply material_limit.2.2.2.1
  apply h _ material_limit.1
  rintro _ rfl
  exact (exact_column original model.1 model.2).1

example : accepts (interpret two loose) (self.conj self.neg).ex ∧
    ¬∃ r, Clause loose r := by
  refine ⟨self_member LP _ material_limit.2.2.2.2.1 ?_, material_limit.2.2.2.2.2.2.1⟩
  rintro _ rfl
  rfl

-- The gap-free restriction in exact_column matters.
example : let v := fun _ : Bool × Bool => Evidence.gap
    Clause v true ∧ ¬accepts (interpret two v) claim := by
  intro v
  exact ⟨fun _ => rfl, Bool.false_ne_true⟩

end StudyQuantifiedLPTests
