module

import Philosophy.Logic.Studies.Types

namespace StudyTypes
open Philosophy.Logic.Studies.Types

/- Three increments give one function uniformly on every input. -/
example : Church.Iterate Nat.succ (fun n => n + 3) :=
  (Church.uniform_iff ..).mpr ⟨2, fun _ => rfl⟩

example : ¬Church.Iterate Nat.succ id := by
  intro h
  have pos := h (fun f => 0 < f 0) (by decide) (fun _ _ => Nat.zero_lt_succ _)
  exact Nat.lt_irrefl _ pos

/- The double halving map has a unique fixed point, which must
already be fixed by one halving. -/
example (x : Nat) (h : x / 2 / 2 = x) : x / 2 = x := by
  have it : Church.Iterate (fun n : Nat => n / 2) (fun n => n / 2 / 2) :=
    (Church.uniform_iff ..).mpr ⟨1, fun _ => rfl⟩
  apply Church.fixed_point it x h
  intro y fixed
  omega

open Dependent

/- Divide 17 by 5, with the remainder living in Fin 5. -/
example : (division 4).1 17 = 3 ∧ ((division 4).2 17).1.val = 2 :=
  ⟨rfl, rfl⟩

example : ¬Nonempty (Σ q : Nat, Certificate 0 17 q) :=
  (division_boundary 4 17).2.2

/- The output type itself can depend on the input. -/
example : Σ f : ((n : Nat) → Fin (n + 1)), (n : Nat) → Same (f n).val n :=
  select (B := fun n => Fin (n + 1)) (fun n y => Same y.val n)
    (fun n => ⟨⟨n, Nat.lt_succ_self n⟩, .refl⟩)

end StudyTypes
