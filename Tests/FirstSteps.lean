module

import Philosophy.Logic.Studies.Modal

/-! Does a necessary claim hold at the present world? -/

open Philosophy.Logic.Studies.Modal

-- Supply the premise that each world can see itself.
private theorem with_self_access {W : Type} (r : W → W → Prop) (self : ∀ w, r w w) :
    ∀ p w, box r p w → p w :=
  (t_iff r).mpr self

-- In a one-world model with no edges, even falsehood is necessary.
private theorem without_access :
    ¬ (∀ (p : Unit → Prop) w, box (fun _ _ => False) p w → p w) := by
  intro rule
  exact rule (fun _ => False) () (fun _ edge => edge)
