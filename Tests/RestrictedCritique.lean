module

import Philosophy.Critiques.Ontological.Restricted

namespace Tests.RestrictedCritique

open Philosophy.Arguments.Ontological
open Philosophy.Critiques.Ontological
open Philosophy.Critiques.Ontological.Restricted
open ScottKB ScottKB.Admissible ScottKB.Varying PropertyRanges Anonymity
open ScottKB.Tests (allR Three)

example : ¬ dia allR (ex (god fixed tally)) true := hearing.2.2.2.2 true

example : valid (box allR (ex (god fixed (pointed (fun _ => Three.a))))) ∧
    ¬ valid (dia allR (ex (god fixed tally))) :=
  ⟨cancellation.2.1, fun h => cancellation.2.2.2.2.1 ((possible_iff hearing.1 sym_all).mpr h)⟩

example : box allR (ex (qualified symmetric (pointed id) swap)) true :=
  (island flip_model sym_all flip_meets flip_open.1 true).2.2.2 rfl

example : ¬ box allR (ex (qualified symmetric (pointed id) still)) true :=
  fun h => island_limit.2.2.2.1 (h false trivial)

example : ¬ ex (qualified symmetric (pointed id) (neg swap)) false :=
  fun h => (island_limit.2.2.2.2 false).2
    ((island flip_model sym_all flip_meets (flip_model.complements _ flip_open.1) false).2.2.1.mpr h)

open Kant.Determination in
example : divides allR everywhere everywhere (nec D everywhere allR) true ∧
    ¬ divides allR everywhere everywhere (nec (EdgeRigid allR (I := Bool)) everywhere allR) true :=
  ⟨determination.2.2.1, determination.2.2.2.2.2.2⟩

example : ¬ valid (second (nec byWorld everywhere allR)) :=
  fun five => (denial empty_world.1 sym_all).mp five true empty_world.2.2.2.2.1

example : Hume.Separate (allR true) (god symmetric (pointed id)) ∧
    ¬ Hume.Gap (allR true) (god symmetric (pointed id)) :=
  ⟨separate_loss.2.2.2.2.2.1 true, separate_loss.2.2.2.2.2.2 true⟩

example : ¬ ParamClosed symmetric := fun h =>
  fixed_parameter flip_model sym_all h true (separate_loss.2.2.2.2.2.1 true)

-- With the full Scott range no symmetric model is possible on this frame.
example (p : Positive Bool Bool) : ¬ Scott allR p :=
  fun sc => Bool.noConfusion ((diagonal sc.a1a sc.a2 sc.a5 sym_all true false).mp trivial)

end Tests.RestrictedCritique
