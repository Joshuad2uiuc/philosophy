module

import Init

/-!
# Quine · Inscrutability of reference

Which partial gesture records rule out grouping by rabbit?

Ear and tail have one owner. Each row completes a free additional binary predicate, distinct
from equality, on four ordered pairs. A grouping is possible when some completion is constant on
all four. The old manual is held fixed.

## Boolean variables

* `va` — ear–ear answer
* `vb` — ear–tail answer
* `vc` — tail–ear answer
* `vd` — tail–tail answer
* `vx` — ear–tail was recorded
* `vy` — tail–ear was recorded

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* diagonal — `(a ∧ d)`
* cross — `(¬x ∧ ¬y)`
* observed — `((x → ¬b) ∧ (y → ¬c))`

Initial goal G — `((a ↔ d) ∧ ((a ↔ b) ∧ (a ↔ c)))`

* P1 (allow) — `(a ∧ (d ∧ (¬x ∧ (¬y ∧ (b ∧ c)))))`
* P2 (allow) — `(a ∧ (d ∧ (x ∧ ¬b)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Inscrutability

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) &&
      (!((va == vd) && ((va == vb) && (va == vc))))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) && (va
      && (vd && ((!vx) && ((!vy) && (vb && vc)))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r0_probe2_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) && (va
      && (vd && (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

-- Round 1. Test the goal ¬((a ↔ d) ∧ ((a ↔ b) ∧ (a ↔ c))).

theorem r1_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) &&
      (!(!((va == vd) && ((va == vb) && (va == vc)))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r1_original_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) &&
      (!((va == vd) && ((va == vb) && (va == vc))))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) && (va
      && (vd && ((!vx) && ((!vy) && (vb && vc)))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r1_probe2_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) && (va
      && (vd && (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

-- Round 2. Set the symmetry premise to (b ↔ c).

theorem r2_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc))) && (vb
      == vc)) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc))) && (vb
      == vc)) && (!(!((va == vd) && ((va == vb) && (va == vc)))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r2_original_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc))) && (vb
      == vc)) && (!((va == vd) && ((va == vb) && (va == vc))))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc))) && (vb
      == vc)) && (va && (vd && ((!vx) && ((!vy) && (vb && vc)))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r2_probe2_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && ((!vx) && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc))) && (vb
      == vc)) && (va && (vd && (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

-- Round 3. Set the cross premise to (x ∧ ¬y).

theorem r3_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && (vx && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc))) && (vb ==
      vc)) = true := by
  exact ⟨true, false, false, true, true, false, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc))) && (vb ==
      vc)) && (!(!((va == vd) && ((va == vb) && (va == vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r3_original_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && (vx && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc))) && (vb ==
      vc)) && (!((va == vd) && ((va == vb) && (va == vc))))) = true := by
  exact ⟨true, false, false, true, true, false, by decide⟩

theorem r3_probe1_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc))) && (vb ==
      vc)) && (va && (vd && ((!vx) && ((!vy) && (vb && vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r3_probe2_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && (vx && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc))) && (vb ==
      vc)) && (va && (vd && (vx && (!vb))))) = true := by
  exact ⟨true, false, false, true, true, false, by decide⟩

-- Round 4. Remove the symmetry premise.

theorem r4_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && (vx && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) = true := by
  exact ⟨true, false, false, true, true, false, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) &&
      (!(!((va == vd) && ((va == vb) && (va == vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r4_original_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && (vx && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) && (!((va
      == vd) && ((va == vb) && (va == vc))))) = true := by
  exact ⟨true, false, false, true, true, false, by decide⟩

theorem r4_probe1_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) && (va &&
      (vd && ((!vx) && ((!vy) && (vb && vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r4_probe2_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && (vx && (!vy)) && (((!vx) || (!vb)) && ((!vy) || (!vc)))) && (va &&
      (vd && (vx && (!vb))))) = true := by
  exact ⟨true, false, false, true, true, false, by decide⟩

-- Round 5. Set the observed premise to ((x → b) ∧ (y → ¬c)).

theorem r5_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && (vx && (!vy)) && (((!vx) || vb) && ((!vy) || (!vc)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && (vx && (!vy)) && (((!vx) || vb) && ((!vy) || (!vc)))) && (!(!((va
      == vd) && ((va == vb) && (va == vc)))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r5_original_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && (vx && (!vy)) && (((!vx) || vb) && ((!vy) || (!vc)))) && (!((va ==
      vd) && ((va == vb) && (va == vc))))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem r5_probe1_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && (!vy)) && (((!vx) || vb) && ((!vy) || (!vc)))) && (va &&
      (vd && ((!vx) && ((!vy) && (vb && vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r5_probe2_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && (!vy)) && (((!vx) || vb) && ((!vy) || (!vc)))) && (va &&
      (vd && (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

-- Round 6. Test the goal ((a ↔ d) ∧ ((a ↔ b) ∧ (a ↔ c))).

theorem r6_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && (vx && (!vy)) && (((!vx) || vb) && ((!vy) || (!vc)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && (vx && (!vy)) && (((!vx) || vb) && ((!vy) || (!vc)))) && (!((va ==
      vd) && ((va == vb) && (va == vc))))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem r6_probe1_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && (!vy)) && (((!vx) || vb) && ((!vy) || (!vc)))) && (va &&
      (vd && ((!vx) && ((!vy) && (vb && vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r6_probe2_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && (!vy)) && (((!vx) || vb) && ((!vy) || (!vc)))) && (va &&
      (vd && (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

-- Round 7. Set the cross premise to (x ∧ y).

theorem r7_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || (!vc)))) = true := by
  exact ⟨true, true, false, true, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || (!vc)))) && (!((va ==
      vd) && ((va == vb) && (va == vc))))) = true := by
  exact ⟨true, true, false, true, true, true, by decide⟩

theorem r7_probe1_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || (!vc)))) && (va && (vd
      && ((!vx) && ((!vy) && (vb && vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || (!vc)))) && (va && (vd
      && (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

-- Round 8. Test the goal ¬((a ↔ d) ∧ ((a ↔ b) ∧ (a ↔ c))).

theorem r8_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || (!vc)))) = true := by
  exact ⟨true, true, false, true, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || (!vc)))) && (!(!((va ==
      vd) && ((va == vb) && (va == vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r8_original_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || (!vc)))) && (!((va ==
      vd) && ((va == vb) && (va == vc))))) = true := by
  exact ⟨true, true, false, true, true, true, by decide⟩

theorem r8_probe1_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || (!vc)))) && (va && (vd
      && ((!vx) && ((!vy) && (vb && vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || (!vc)))) && (va && (vd
      && (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

-- Round 9. Set the observed premise to ((x → b) ∧ (y → c)).

theorem r9_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd vx vy : Bool,
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) && (!(!((va == vd)
      && ((va == vb) && (va == vc)))))) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

theorem r9_original_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) && (!((va == vd)
      && ((va == vb) && (va == vc))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r9_probe1_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) && (va && (vd &&
      ((!vx) && ((!vy) && (vb && vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) && (va && (vd &&
      (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

-- Round 10. Test the goal ((a ↔ d) ∧ ((a ↔ b) ∧ (a ↔ c))).

theorem r10_premises_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) && (!((va == vd)
      && ((va == vb) && (va == vc))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r10_probe1_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) && (va && (vd &&
      ((!vx) && ((!vy) && (vb && vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd vx vy : Bool) :
    (((va && vd) && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) && (va && (vd &&
      (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

-- Round 11. Set the diagonal premise to a.

theorem r11_premises_witness : ∃ va vb vc vx vy : Bool,
    (va && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) = true := by
  exact ⟨true, true, true, true, true, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd vx vy : Bool,
    ((va && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) && (!((va == vd) && ((va
      == vb) && (va == vc))))) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

theorem r11_probe1_excluded (va vb vc vd vx vy : Bool) :
    ((va && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) && (va && (vd && ((!vx) &&
      ((!vy) && (vb && vc)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd vx vy : Bool) :
    ((va && (vx && vy) && (((!vx) || vb) && ((!vy) || vc))) && (va && (vd && (vx &&
      (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx vy; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb vc vd : Bool,
    (((va == vd) && ((va == vb) && (va == vc)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd vx vy : Bool,
    ((va && (vd && ((!vx) && ((!vy) && (vb && vc)))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem p2_for_p2_possible : ∃ va vb vd vx : Bool,
    ((va && (vd && (vx && (!vb))))) = true := by
  exact ⟨true, false, true, true, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vd vx vy : Bool,
    (((va == vd) && ((va == vb) && (va == vc))) && (va && (vd && ((!vx) && ((!vy) &&
      (vb && vc)))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem g_p2_for_p2_impossible (va vb vc vd vx : Bool) :
    (((va == vd) && ((va == vb) && (va == vc))) && (va && (vd && (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx; decide +kernel)

theorem p1_p2_for_p1_possible : ∃ va vb vc vd vx vy : Bool,
    ((va && (vd && ((!vx) && ((!vy) && (vb && vc)))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem p1_p2_for_p2_possible : ∃ va vb vd vx : Bool,
    ((va && (vd && (vx && (!vb))))) = true := by
  exact ⟨true, false, true, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vd vx vy : Bool,
    (((va == vd) && ((va == vb) && (va == vc))) && (va && (vd && ((!vx) && ((!vy) &&
      (vb && vc)))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem g_p1_p2_for_p2_impossible (va vb vc vd vx : Bool) :
    (((va == vd) && ((va == vb) && (va == vc))) && (va && (vd && (vx && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vx; decide +kernel)

end Philosophy.Tests.Boolean.Inscrutability
