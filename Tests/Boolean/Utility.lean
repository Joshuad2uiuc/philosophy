module

import Init

/-!
# Mill · The proof of utility

Can private units reverse a public choice?

Compare (2,0) to (0,1). Each private multiplier is one or three, preserving both private orders.
Sum the scaled amounts. A possible final squaring of the total leaves the same strict
comparisons. No empirical calibration.

## Boolean variables

* `vx` — first multiplier is three
* `vy` — second multiplier is three
* `va` — first allocation strictly wins
* `vb` — second allocation strictly wins
* `ve` — one reported unit for either recipient gives equal social value at zero
* `vs` — square the aggregate after summing
* `vz` — first recipient’s next score increment grows between zero and one unit

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* increments — `z ↔ s`
* ordering — `a ↔ (x ∨ ¬y)`
* reverse — `b ↔ (¬x ∧ y)`
* equality — `e ↔ (x ↔ y)`

Initial goal G — `a`

* P1 (allow) — `(¬x ∧ y) ∧ (b ∧ ¬e)`
* P2 (forbid) — `(x ↔ y) ∧ ¬e`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Utility

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy))) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy))) && (!va)) = true := by
  exact ⟨false, true, false, true, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy))) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, false, true, false, false, false, by decide⟩

theorem r0_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy))) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 1. Set the outer premise to s.

theorem r1_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs) = true := by
  exact ⟨true, false, true, false, false, true, true, by decide⟩

theorem r1_conclusion_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs) && (!va)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r1_probe1_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r1_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 2. Set the scale premise to y.

theorem r2_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy) && (!va)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r2_probe1_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r2_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 3. Test the goal b.

theorem r3_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r3_conclusion_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy) && (!vb)) = true := by
  exact ⟨true, true, true, false, true, true, true, by decide⟩

theorem r3_original_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy) && (!va)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r3_probe1_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r3_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 4. Set the anchor premise to ¬x.

theorem r4_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy && (!vx)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r4_conclusion_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy && (!vx)) && (!vb)) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r4_original_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy && (!vx)) && (!va)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r4_probe1_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy && (!vx)) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r4_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy && (!vx)) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 5. Test the goal b ∧ ¬e.

theorem r5_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy && (!vx)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r5_conclusion_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy && (!vx)) && (!(vb && (!ve)))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r5_original_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy && (!vx)) && (!va)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r5_probe1_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy && (!vx)) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r5_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && vy && (!vx)) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 6. Remove the scale premise.

theorem r6_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (!vx)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (!vx)) && (!(vb && (!ve)))) = true := by
  exact ⟨false, false, true, false, true, true, true, by decide⟩

theorem r6_original_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (!vx)) && (!va)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r6_probe1_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (!vx)) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r6_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (!vx)) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 7. Test the goal a ↔ e.

theorem r7_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (!vx)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r7_conclusion_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (!vx)) && (!(va == ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r7_original_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (!vx)) && (!va)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r7_probe1_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (!vx)) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r7_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (!vx)) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 8. Remove the anchor premise.

theorem r8_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs) = true := by
  exact ⟨true, false, true, false, false, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs) && (!(va == ve))) = true := by
  exact ⟨true, false, true, false, false, true, true, by decide⟩

theorem r8_original_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs) && (!va)) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r8_probe1_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, false, true, false, true, true, by decide⟩

theorem r8_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 9. Set the common premise to x ↔ y.

theorem r9_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (vx == vy)) = true := by
  exact ⟨false, false, true, false, true, true, true, by decide⟩

theorem r9_conclusion_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (vx == vy)) && (!(va == ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r9_original_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (vx == vy)) && (!va)) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r9_probe1_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (vx == vy)) && (((!vx) && vy) && (vb && (!ve)))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r9_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (vx == vy)) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 10. Test the goal a ∧ e.

theorem r10_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (vx == vy)) = true := by
  exact ⟨false, false, true, false, true, true, true, by decide⟩

theorem r10_conclusion_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (vx == vy)) && (!(va && ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r10_original_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (vx == vy)) && (!va)) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r10_probe1_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (vx == vy)) && (((!vx) && vy) && (vb && (!ve)))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r10_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && vs && (vx == vy)) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 11. Remove the outer premise.

theorem r11_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy)) = true := by
  exact ⟨false, false, true, false, true, false, false, by decide⟩

theorem r11_conclusion_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy)) && (!(va && ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r11_original_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy)) && (!va)) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r11_probe1_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy)) && (((!vx) && vy) && (vb && (!ve)))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r11_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy)) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 12. Test the goal (a ∧ e) ∧ ¬z.

theorem r12_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy)) = true := by
  exact ⟨false, false, true, false, true, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vx vy va vb ve vs vz : Bool,
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy)) && (!((va && ve) && (!vz)))) = true := by
  exact ⟨false, false, true, false, true, true, true, by decide⟩

theorem r12_original_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy)) && (!va)) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r12_probe1_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy)) && (((!vx) && vy) && (vb && (!ve)))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r12_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy)) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Round 13. Set the outer premise to ¬s.

theorem r13_premises_witness : ∃ vx vy va vb ve vs vz : Bool,
    ((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy) && (!vs)) = true := by
  exact ⟨false, false, true, false, true, false, false, by decide⟩

theorem r13_conclusion_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy) && (!vs)) && (!((va && ve) && (!vz)))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r13_original_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy) && (!vs)) && (!va)) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r13_probe1_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy) && (!vs)) && (((!vx) && vy) && (vb && (!ve)))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

theorem r13_probe2_excluded (vx vy va vb ve vs vz : Bool) :
    (((vz == vs) && (va == (vx || (!vy))) && (vb == ((!vx) && vy)) && (ve == (vx ==
      vy)) && (vx == vy) && (!vs)) && ((vx == vy) && (!ve))) = false := by
  first
  | grind
  | (revert vx vy va vb ve vs vz; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va : Bool,
    (va) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vx vy vb ve : Bool,
    ((((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, true, false, by decide⟩

theorem p2_possible : ∃ vx vy ve : Bool,
    ((!((vx == vy) && (!ve)))) = true := by
  exact ⟨true, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vx vy va vb ve : Bool,
    (va && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, true, true, false, by decide⟩

theorem g_p2_possible : ∃ vx vy va ve : Bool,
    (va && (!((vx == vy) && (!ve)))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vx vy vb ve : Bool,
    ((!((vx == vy) && (!ve))) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vx vy va vb ve : Bool,
    (va && (!((vx == vy) && (!ve))) && (((!vx) && vy) && (vb && (!ve)))) = true := by
  exact ⟨false, true, true, true, false, by decide⟩

end Philosophy.Tests.Boolean.Utility
