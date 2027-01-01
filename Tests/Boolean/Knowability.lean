module

import Init

/-!
# Fitch · The knowability paradox

Can a newcomer know that nobody on the roster knows?

Lamp on at actuality X and at Y, off at Z. One incumbent previously ignorant at X, previously
expert at Y. New observer now considers X plus any marked alternatives. Knowledge means truth
throughout this list. The incumbent may learn or forget.

## Boolean variables

* `vy` — Y retained
* `vz` — Z retained
* `vx` — the incumbent knows the lamp is on now at X
* `ve` — the incumbent knows it now at Y
* `vg` — new observer counted in current report
* `vk` — new observer knows it at Y

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* roster — `¬g`
* current — `¬x`
* seeing — `¬z`

Initial goal G — `((¬z ∧ ¬x) ∧ ((g → z) ∧ (y → (¬e ∧ (g → ¬k)))))`

* P1 (allow) — `(((y ∧ ¬z) ∧ (¬x ∧ e)) ∧ ¬g)`
* P2 (allow) — `(((¬y ∧ ¬z) ∧ x) ∧ g)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Knowability

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vz vx vg : Bool,
    ((!vg) && (!vx) && (!vz)) = true := by
  exact ⟨false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vy vz vx ve vg vk : Bool,
    (((!vg) && (!vx) && (!vz)) && (!(((!vz) && (!vx)) && (((!vg) || vz) && ((!vy) ||
      ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r0_probe1_witness : ∃ vy vz vx ve vg : Bool,
    (((!vg) && (!vx) && (!vz)) && (((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem r0_probe2_excluded (vy vz vx vg : Bool) :
    (((!vg) && (!vx) && (!vz)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx vg; decide +kernel)

-- Round 1. Set the expert premise to e.

theorem r1_premises_witness : ∃ vz vx ve vg : Bool,
    ((!vg) && (!vx) && (!vz) && ve) = true := by
  exact ⟨false, false, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ vy vz vx ve vg vk : Bool,
    (((!vg) && (!vx) && (!vz) && ve) && (!(((!vz) && (!vx)) && (((!vg) || vz) &&
      ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vy vz vx ve vg : Bool,
    (((!vg) && (!vx) && (!vz) && ve) && (((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem r1_probe2_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && (!vx) && (!vz) && ve) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 2. Set the view premise to ¬y.

theorem r2_premises_witness : ∃ vy vz vx ve vg : Bool,
    ((!vg) && (!vx) && (!vz) && ve && (!vy)) = true := by
  exact ⟨false, false, false, true, false, by decide⟩

theorem r2_conclusion_excluded (vy vz vx ve vg vk : Bool) :
    (((!vg) && (!vx) && (!vz) && ve && (!vy)) && (!(((!vz) && (!vx)) && (((!vg) || vz)
      && ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg vk; decide +kernel)

theorem r2_probe1_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && (!vx) && (!vz) && ve && (!vy)) && (((vy && (!vz)) && ((!vx) && ve)) &&
      (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r2_probe2_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && (!vx) && (!vz) && ve && (!vy)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 3. Set the roster premise to g.

theorem r3_premises_witness : ∃ vy vz vx ve vg : Bool,
    (vg && (!vx) && (!vz) && ve && (!vy)) = true := by
  exact ⟨false, false, false, true, true, by decide⟩

theorem r3_conclusion_witness : ∃ vy vz vx ve vg vk : Bool,
    ((vg && (!vx) && (!vz) && ve && (!vy)) && (!(((!vz) && (!vx)) && (((!vg) || vz) &&
      ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨false, false, false, true, true, false, by decide⟩

theorem r3_probe1_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && (!vz) && ve && (!vy)) && (((vy && (!vz)) && ((!vx) && ve)) &&
      (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r3_probe2_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && (!vz) && ve && (!vy)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 4. Remove the seeing premise.

theorem r4_premises_witness : ∃ vy vx ve vg : Bool,
    (vg && (!vx) && ve && (!vy)) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ vy vz vx ve vg vk : Bool,
    ((vg && (!vx) && ve && (!vy)) && (!(((!vz) && (!vx)) && (((!vg) || vz) && ((!vy)
      || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨false, false, false, true, true, false, by decide⟩

theorem r4_probe1_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && ve && (!vy)) && (((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r4_probe2_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && ve && (!vy)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 5. Test the goal (¬z ∧ ¬y).

theorem r5_premises_witness : ∃ vy vx ve vg : Bool,
    (vg && (!vx) && ve && (!vy)) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem r5_conclusion_witness : ∃ vy vz vx ve vg : Bool,
    ((vg && (!vx) && ve && (!vy)) && (!((!vz) && (!vy)))) = true := by
  exact ⟨false, true, false, true, true, by decide⟩

theorem r5_original_witness : ∃ vy vz vx ve vg vk : Bool,
    ((vg && (!vx) && ve && (!vy)) && (!(((!vz) && (!vx)) && (((!vg) || vz) && ((!vy)
      || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨false, false, false, true, true, false, by decide⟩

theorem r5_probe1_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && ve && (!vy)) && (((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r5_probe2_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && ve && (!vy)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 6. Set the seeing premise to ¬z.

theorem r6_premises_witness : ∃ vy vz vx ve vg : Bool,
    (vg && (!vx) && ve && (!vy) && (!vz)) = true := by
  exact ⟨false, false, false, true, true, by decide⟩

theorem r6_conclusion_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && ve && (!vy) && (!vz)) && (!((!vz) && (!vy)))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r6_original_witness : ∃ vy vz vx ve vg vk : Bool,
    ((vg && (!vx) && ve && (!vy) && (!vz)) && (!(((!vz) && (!vx)) && (((!vg) || vz) &&
      ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨false, false, false, true, true, false, by decide⟩

theorem r6_probe1_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && ve && (!vy) && (!vz)) && (((vy && (!vz)) && ((!vx) && ve)) &&
      (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r6_probe2_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && ve && (!vy) && (!vz)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 7. Remove the view premise.

theorem r7_premises_witness : ∃ vz vx ve vg : Bool,
    (vg && (!vx) && ve && (!vz)) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ vy vz vx ve vg : Bool,
    ((vg && (!vx) && ve && (!vz)) && (!((!vz) && (!vy)))) = true := by
  exact ⟨true, false, false, true, true, by decide⟩

theorem r7_original_witness : ∃ vy vz vx ve vg vk : Bool,
    ((vg && (!vx) && ve && (!vz)) && (!(((!vz) && (!vx)) && (((!vg) || vz) && ((!vy)
      || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨false, false, false, true, true, false, by decide⟩

theorem r7_probe1_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && ve && (!vz)) && (((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r7_probe2_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && ve && (!vz)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 8. Set the expert premise to ¬e.

theorem r8_premises_witness : ∃ vz vx ve vg : Bool,
    (vg && (!vx) && (!ve) && (!vz)) = true := by
  exact ⟨false, false, false, true, by decide⟩

theorem r8_conclusion_witness : ∃ vy vz vx ve vg : Bool,
    ((vg && (!vx) && (!ve) && (!vz)) && (!((!vz) && (!vy)))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem r8_original_witness : ∃ vy vz vx ve vg vk : Bool,
    ((vg && (!vx) && (!ve) && (!vz)) && (!(((!vz) && (!vx)) && (((!vg) || vz) &&
      ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨false, false, false, false, true, false, by decide⟩

theorem r8_probe1_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && (!ve) && (!vz)) && (((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r8_probe2_excluded (vy vz vx ve vg : Bool) :
    ((vg && (!vx) && (!ve) && (!vz)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 9. Set the roster premise to ¬g.

theorem r9_premises_witness : ∃ vz vx ve vg : Bool,
    ((!vg) && (!vx) && (!ve) && (!vz)) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vy vz vx ve vg : Bool,
    (((!vg) && (!vx) && (!ve) && (!vz)) && (!((!vz) && (!vy)))) = true := by
  exact ⟨true, false, false, false, false, by decide⟩

theorem r9_original_excluded (vy vz vx ve vg vk : Bool) :
    (((!vg) && (!vx) && (!ve) && (!vz)) && (!(((!vz) && (!vx)) && (((!vg) || vz) &&
      ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg vk; decide +kernel)

theorem r9_probe1_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && (!vx) && (!ve) && (!vz)) && (((vy && (!vz)) && ((!vx) && ve)) &&
      (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r9_probe2_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && (!vx) && (!ve) && (!vz)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 10. Test the goal ((¬z ∧ ¬x) ∧ ((g → z) ∧ (y → (¬e ∧ (g → ¬k))))).

theorem r10_premises_witness : ∃ vz vx ve vg : Bool,
    ((!vg) && (!vx) && (!ve) && (!vz)) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem r10_conclusion_excluded (vy vz vx ve vg vk : Bool) :
    (((!vg) && (!vx) && (!ve) && (!vz)) && (!(((!vz) && (!vx)) && (((!vg) || vz) &&
      ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg vk; decide +kernel)

theorem r10_probe1_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && (!vx) && (!ve) && (!vz)) && (((vy && (!vz)) && ((!vx) && ve)) &&
      (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r10_probe2_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && (!vx) && (!ve) && (!vz)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 11. Set the current premise to x.

theorem r11_premises_witness : ∃ vz vx ve vg : Bool,
    ((!vg) && vx && (!ve) && (!vz)) = true := by
  exact ⟨false, true, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vy vz vx ve vg vk : Bool,
    (((!vg) && vx && (!ve) && (!vz)) && (!(((!vz) && (!vx)) && (((!vg) || vz) &&
      ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem r11_probe1_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && vx && (!ve) && (!vz)) && (((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r11_probe2_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && vx && (!ve) && (!vz)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 12. Test the goal (¬z ∧ ¬y).

theorem r12_premises_witness : ∃ vz vx ve vg : Bool,
    ((!vg) && vx && (!ve) && (!vz)) = true := by
  exact ⟨false, true, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vy vz vx ve vg : Bool,
    (((!vg) && vx && (!ve) && (!vz)) && (!((!vz) && (!vy)))) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem r12_original_witness : ∃ vy vz vx ve vg vk : Bool,
    (((!vg) && vx && (!ve) && (!vz)) && (!(((!vz) && (!vx)) && (((!vg) || vz) &&
      ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem r12_probe1_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && vx && (!ve) && (!vz)) && (((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r12_probe2_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && vx && (!ve) && (!vz)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 13. Set the view premise to ¬y.

theorem r13_premises_witness : ∃ vy vz vx ve vg : Bool,
    ((!vg) && vx && (!ve) && (!vz) && (!vy)) = true := by
  exact ⟨false, false, true, false, false, by decide⟩

theorem r13_conclusion_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && vx && (!ve) && (!vz) && (!vy)) && (!((!vz) && (!vy)))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r13_original_witness : ∃ vy vz vx ve vg vk : Bool,
    (((!vg) && vx && (!ve) && (!vz) && (!vy)) && (!(((!vz) && (!vx)) && (((!vg) || vz)
      && ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem r13_probe1_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && vx && (!ve) && (!vz) && (!vy)) && (((vy && (!vz)) && ((!vx) && ve)) &&
      (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r13_probe2_excluded (vy vz vx ve vg : Bool) :
    (((!vg) && vx && (!ve) && (!vz) && (!vy)) && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

-- Round 14. Set the roster premise to g.

theorem r14_premises_witness : ∃ vy vz vx ve vg : Bool,
    (vg && vx && (!ve) && (!vz) && (!vy)) = true := by
  exact ⟨false, false, true, false, true, by decide⟩

theorem r14_conclusion_excluded (vy vz vx ve vg : Bool) :
    ((vg && vx && (!ve) && (!vz) && (!vy)) && (!((!vz) && (!vy)))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r14_original_witness : ∃ vy vz vx ve vg vk : Bool,
    ((vg && vx && (!ve) && (!vz) && (!vy)) && (!(((!vz) && (!vx)) && (((!vg) || vz) &&
      ((!vy) || ((!ve) && ((!vg) || (!vk)))))))) = true := by
  exact ⟨false, false, true, false, true, false, by decide⟩

theorem r14_probe1_excluded (vy vz vx ve vg : Bool) :
    ((vg && vx && (!ve) && (!vz) && (!vy)) && (((vy && (!vz)) && ((!vx) && ve)) &&
      (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg; decide +kernel)

theorem r14_probe2_witness : ∃ vy vz vx ve vg : Bool,
    ((vg && vx && (!ve) && (!vz) && (!vy)) && ((((!vy) && (!vz)) && vx) && vg)) = true := by
  exact ⟨false, false, true, false, true, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vy vz vx ve vg vk : Bool,
    ((((!vz) && (!vx)) && (((!vg) || vz) && ((!vy) || ((!ve) && ((!vg) || (!vk))))))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vy vz vx ve vg : Bool,
    ((((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem p2_for_p2_possible : ∃ vy vz vx vg : Bool,
    (((((!vy) && (!vz)) && vx) && vg)) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem g_p1_for_p1_impossible (vy vz vx ve vg vk : Bool) :
    ((((!vz) && (!vx)) && (((!vg) || vz) && ((!vy) || ((!ve) && ((!vg) || (!vk))))))
      && (((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg vk; decide +kernel)

theorem g_p2_for_p2_impossible (vy vz vx ve vg vk : Bool) :
    ((((!vz) && (!vx)) && (((!vg) || vz) && ((!vy) || ((!ve) && ((!vg) || (!vk))))))
      && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg vk; decide +kernel)

theorem p1_p2_for_p1_possible : ∃ vy vz vx ve vg : Bool,
    ((((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem p1_p2_for_p2_possible : ∃ vy vz vx vg : Bool,
    (((((!vy) && (!vz)) && vx) && vg)) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vy vz vx ve vg vk : Bool) :
    ((((!vz) && (!vx)) && (((!vg) || vz) && ((!vy) || ((!ve) && ((!vg) || (!vk))))))
      && (((vy && (!vz)) && ((!vx) && ve)) && (!vg))) = false := by
  first
  | grind
  | (revert vy vz vx ve vg vk; decide +kernel)

theorem g_p1_p2_for_p2_impossible (vy vz vx ve vg vk : Bool) :
    ((((!vz) && (!vx)) && (((!vg) || vz) && ((!vy) || ((!ve) && ((!vg) || (!vk))))))
      && ((((!vy) && (!vz)) && vx) && vg)) = false := by
  first
  | grind
  | (revert vy vz vx ve vg vk; decide +kernel)

end Philosophy.Tests.Boolean.Knowability
