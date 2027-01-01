module

import Init

/-!
A second semantics can live in this package without importing Foundation or
implementing a shared interface. Predicate validity is evaluated at each world.
-/
namespace Independent

def box {W : Type} (r : W → W → Prop) (p : W → Prop) (w : W) :=
  ∀ v, r w v → p v

theorem box_elim_iff_reflexive {W : Type} (r : W → W → Prop) :
    (∀ p w, box r p w → p w) ↔ ∀ w, r w w := by
  constructor
  · intro elim w
    exact elim (r w) w (fun _ edge => edge)
  · intro reflR p w h
    exact h w (reflR w)

example : ¬ ∀ p w, box (fun _ _ : Unit => False) p w → p w :=
  fun h => (box_elim_iff_reflexive _).mp h ()

end Independent
