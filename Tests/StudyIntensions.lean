module

import Philosophy.Logic.Studies.Intensions

namespace IntensionsTests
open Philosophy.Logic.Studies.Intensions

example : ¬Concept.RigidAt Concept.tomorrow false id :=
  fun h => Concept.rotating_chair.2.2.1
    (((Concept.scope_iff_rigid _ _ _).mpr h _).mp Concept.rotating_chair.2.1)

example (R : Bool → Bool → Prop) (w : Bool) (P : Bool → Bool → Prop) :
    Concept.DeRe R w (fun _ => false) P ↔ Concept.DeDicto R w (fun _ => false) P :=
  (Concept.scope_iff_rigid ..).mpr (fun _ _ => rfl) P

def table (i : Bool) : Mass.Timber := ⟨fun x => x.1 = i, (i, false), rfl⟩

example : Mass.furniture (Mass.sum (table false) (table true)) :=
  Mass.same_stock.2.2.2.1 _ _ (fun _ _ _ h => h) (fun _ _ _ h => h)

example : ¬Mass.FiniteCover Mass.bounded := by
  obtain ⟨c, d, _, noTotal⟩ := Mass.bounded_without_total
  exact fun cover => noTotal ((Mass.representation_iff _).mpr ⟨c, d, cover⟩)

end IntensionsTests
