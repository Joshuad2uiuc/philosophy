module

import Philosophy.Logic.Studies.Provability

namespace StudyProvabilityTests
open Philosophy.Logic.Studies.Modal Philosophy.Logic.Studies.Provability

def down (x y : Fin 3) := y.val < x.val

theorem finite_chain : Lob down :=
  of_rank _ Fin.val (fun _ _ _ a b => Nat.lt_trans b a) (fun _ _ h => h)

/-- On this chain every solution is false at the endpoint and true above it. -/
example (p : Fin 3 → Prop) (h : Fixed down p) : ¬p 0 ∧ p 1 ∧ p 2 := by
  have same := (fixed_point finite_chain).2 p h
  exact ⟨fun a => (same 0).mp a (fun y e => Nat.not_lt_zero y.val e),
    (same 1).mpr (fun b => b 0 (by unfold down; decide)),
    (same 2).mpr (fun b => b 0 (by unfold down; decide))⟩

/-- A single loop already defeats the axiom. -/
example : ¬Lob loop :=
  fun h => h (fun _ => False) () (fun y _ b => b y trivial) () trivial

end StudyProvabilityTests
