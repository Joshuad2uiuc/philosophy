module

import Philosophy.Arguments.IsOught.Reconstruction
import Philosophy.Arguments.ShallowPond.Reconstruction
import Philosophy.Arguments.Violinist.Reconstruction

/-! # Nonempty standards for two different accounts of obligation -/

namespace Reuse.Standards
open Philosophy.Arguments IsOught.Reconstruction.DML

section Violinist
open Violinist.Reconstruction

-- A directed claim and a moral requirement quantify over different sets of plans.
private def allowedStandard (p : Policy) (s : Situation) : Standard Plan :=
  ⟨Allowed p s, ⟨_, (admissible p s).1⟩⟩

private def respectStandard (p : Policy) (s : Situation) : Standard Plan :=
  ⟨Respects p s, ⟨_, (admissible p s).2.1⟩⟩

example (p : Policy) (s : Situation) (q : Plan → Prop) :
    Ought p s q ↔ Ability.Ought (allowedStandard p s) q := Iff.rfl

example (p : Policy) (s : Situation) (q : Plan → Prop) :
    Claim p s q ↔ Ability.Ought (respectStandard p s) q := Iff.rfl

end Violinist

section Pond
open ShallowPond.Reconstruction

-- The largest admissible set of rescue levels is itself a permitted policy.
example (c : Rescue) (t : Nat) :
    Requires c t ↔ Ability.Ought ⟨widest c, (feasible c).1⟩ (fun n => t ≤ n) :=
  ⟨fun h => h _ (feasible c), fun h _ ok n hn => h n (ok.2 n hn)⟩

end Pond

-- An unconstrained universal clause would allow a vacuous obligation to do the impossible.
example {A : Type} (s : Standard A) : ¬ Ability.Ought s (fun _ => False) := by
  obtain ⟨x, hx⟩ := s.inhabited
  exact fun h => h x hx

end Reuse.Standards
