module

import Init

/-!
# Moore · The open question argument

Can a leaf fixed in advance handle a new pair?

Two fresh suppositions share descriptive bits x and y. The old rule approves when those bits
agree. A proposed third question asks about coercion. Empirical admission is a separate
restriction on the pair.

## Boolean variables

* `vx` — both acts desired
* `vy` — both endorsed on reflection
* `vj` — first judged good
* `vk` — second judged good
* `vp` — first coerced
* `vq` — second coerced
* `vr` — both admitted as actual possibilities

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* split — `¬(j ↔ k)`

Initial goal G — `(j ↔ (x ↔ y)) ∧ (k ↔ (x ↔ y))`

* P1 (allow) — `¬(j ↔ k) ∧ ¬r`
* P2 (forbid) — `r ∧ ¬(j ↔ k)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.OpenQuestion

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vj vk : Bool,
    ((!(vj == vk))) = true := by
  exact ⟨true, false, by decide⟩

theorem r0_conclusion_witness : ∃ vx vy vj vk : Bool,
    (((!(vj == vk))) && (!((vj == (vx == vy)) && (vk == (vx == vy))))) = true := by
  exact ⟨false, false, true, false, by decide⟩

theorem r0_probe1_witness : ∃ vj vk vr : Bool,
    (((!(vj == vk))) && ((!(vj == vk)) && (!vr))) = true := by
  exact ⟨true, false, false, by decide⟩

theorem r0_probe2_witness : ∃ vj vk vr : Bool,
    (((!(vj == vk))) && (vr && (!(vj == vk)))) = true := by
  exact ⟨true, false, true, by decide⟩

-- Round 1. Set the reflection premise to y.

theorem r1_premises_witness : ∃ vy vj vk : Bool,
    ((!(vj == vk)) && vy) = true := by
  exact ⟨true, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ vx vy vj vk : Bool,
    (((!(vj == vk)) && vy) && (!((vj == (vx == vy)) && (vk == (vx == vy))))) = true := by
  exact ⟨false, true, true, false, by decide⟩

theorem r1_probe1_witness : ∃ vy vj vk vr : Bool,
    (((!(vj == vk)) && vy) && ((!(vj == vk)) && (!vr))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem r1_probe2_witness : ∃ vy vj vk vr : Bool,
    (((!(vj == vk)) && vy) && (vr && (!(vj == vk)))) = true := by
  exact ⟨true, true, false, true, by decide⟩

-- Round 2. Test the goal j ↔ k.

theorem r2_premises_witness : ∃ vy vj vk : Bool,
    ((!(vj == vk)) && vy) = true := by
  exact ⟨true, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ vy vj vk : Bool,
    (((!(vj == vk)) && vy) && (!(vj == vk))) = true := by
  exact ⟨true, true, false, by decide⟩

theorem r2_original_witness : ∃ vx vy vj vk : Bool,
    (((!(vj == vk)) && vy) && (!((vj == (vx == vy)) && (vk == (vx == vy))))) = true := by
  exact ⟨false, true, true, false, by decide⟩

theorem r2_probe1_witness : ∃ vy vj vk vr : Bool,
    (((!(vj == vk)) && vy) && ((!(vj == vk)) && (!vr))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem r2_probe2_witness : ∃ vy vj vk vr : Bool,
    (((!(vj == vk)) && vy) && (vr && (!(vj == vk)))) = true := by
  exact ⟨true, true, false, true, by decide⟩

-- Round 3. Set the worlds premise to r → (j ↔ k).

theorem r3_premises_witness : ∃ vy vj vk vr : Bool,
    ((!(vj == vk)) && vy && ((!vr) || (vj == vk))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vy vj vk vr : Bool,
    (((!(vj == vk)) && vy && ((!vr) || (vj == vk))) && (!(vj == vk))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem r3_original_witness : ∃ vx vy vj vk vr : Bool,
    (((!(vj == vk)) && vy && ((!vr) || (vj == vk))) && (!((vj == (vx == vy)) && (vk ==
      (vx == vy))))) = true := by
  exact ⟨false, true, true, false, false, by decide⟩

theorem r3_probe1_witness : ∃ vy vj vk vr : Bool,
    (((!(vj == vk)) && vy && ((!vr) || (vj == vk))) && ((!(vj == vk)) && (!vr))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem r3_probe2_excluded (vy vj vk vr : Bool) :
    (((!(vj == vk)) && vy && ((!vr) || (vj == vk))) && (vr && (!(vj == vk)))) = false := by
  first
  | grind
  | (revert vy vj vk vr; decide +kernel)

-- Round 4. Test the goal ¬r.

theorem r4_premises_witness : ∃ vy vj vk vr : Bool,
    ((!(vj == vk)) && vy && ((!vr) || (vj == vk))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem r4_conclusion_excluded (vy vj vk vr : Bool) :
    (((!(vj == vk)) && vy && ((!vr) || (vj == vk))) && (!(!vr))) = false := by
  first
  | grind
  | (revert vy vj vk vr; decide +kernel)

theorem r4_original_witness : ∃ vx vy vj vk vr : Bool,
    (((!(vj == vk)) && vy && ((!vr) || (vj == vk))) && (!((vj == (vx == vy)) && (vk ==
      (vx == vy))))) = true := by
  exact ⟨false, true, true, false, false, by decide⟩

theorem r4_probe1_witness : ∃ vy vj vk vr : Bool,
    (((!(vj == vk)) && vy && ((!vr) || (vj == vk))) && ((!(vj == vk)) && (!vr))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem r4_probe2_excluded (vy vj vk vr : Bool) :
    (((!(vj == vk)) && vy && ((!vr) || (vj == vk))) && (vr && (!(vj == vk)))) = false := by
  first
  | grind
  | (revert vy vj vk vr; decide +kernel)

-- Round 5. Remove the split premise.

theorem r5_premises_witness : ∃ vy vj vk vr : Bool,
    (vy && ((!vr) || (vj == vk))) = true := by
  exact ⟨true, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vy vj vk vr : Bool,
    ((vy && ((!vr) || (vj == vk))) && (!(!vr))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem r5_original_witness : ∃ vx vy vj vk vr : Bool,
    ((vy && ((!vr) || (vj == vk))) && (!((vj == (vx == vy)) && (vk == (vx == vy))))) = true := by
  exact ⟨true, true, false, false, false, by decide⟩

theorem r5_probe1_witness : ∃ vy vj vk vr : Bool,
    ((vy && ((!vr) || (vj == vk))) && ((!(vj == vk)) && (!vr))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem r5_probe2_excluded (vy vj vk vr : Bool) :
    ((vy && ((!vr) || (vj == vk))) && (vr && (!(vj == vk)))) = false := by
  first
  | grind
  | (revert vy vj vk vr; decide +kernel)

-- Round 6. Set the sample premise to r.

theorem r6_premises_witness : ∃ vy vj vk vr : Bool,
    (vy && ((!vr) || (vj == vk)) && vr) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ vy vj vk vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && vr) && (!(!vr))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem r6_original_witness : ∃ vx vy vj vk vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && vr) && (!((vj == (vx == vy)) && (vk == (vx ==
      vy))))) = true := by
  exact ⟨true, true, false, false, true, by decide⟩

theorem r6_probe1_excluded (vy vj vk vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && vr) && ((!(vj == vk)) && (!vr))) = false := by
  first
  | grind
  | (revert vy vj vk vr; decide +kernel)

theorem r6_probe2_excluded (vy vj vk vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && vr) && (vr && (!(vj == vk)))) = false := by
  first
  | grind
  | (revert vy vj vk vr; decide +kernel)

-- Round 7. Test the goal (j ↔ (x ↔ y)) ∧ (k ↔ (x ↔ y)).

theorem r7_premises_witness : ∃ vy vj vk vr : Bool,
    (vy && ((!vr) || (vj == vk)) && vr) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem r7_conclusion_witness : ∃ vx vy vj vk vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && vr) && (!((vj == (vx == vy)) && (vk == (vx ==
      vy))))) = true := by
  exact ⟨true, true, false, false, true, by decide⟩

theorem r7_probe1_excluded (vy vj vk vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && vr) && ((!(vj == vk)) && (!vr))) = false := by
  first
  | grind
  | (revert vy vj vk vr; decide +kernel)

theorem r7_probe2_excluded (vy vj vk vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && vr) && (vr && (!(vj == vk)))) = false := by
  first
  | grind
  | (revert vy vj vk vr; decide +kernel)

-- Round 8. Set the anchor premise to x ↔ j.

theorem r8_premises_witness : ∃ vx vy vj vk vr : Bool,
    (vy && ((!vr) || (vj == vk)) && vr && (vx == vj)) = true := by
  exact ⟨false, true, false, false, true, by decide⟩

theorem r8_conclusion_excluded (vx vy vj vk vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && vr && (vx == vj)) && (!((vj == (vx == vy)) && (vk
      == (vx == vy))))) = false := by
  first
  | grind
  | (revert vx vy vj vk vr; decide +kernel)

theorem r8_probe1_excluded (vx vy vj vk vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && vr && (vx == vj)) && ((!(vj == vk)) && (!vr))) = false := by
  first
  | grind
  | (revert vx vy vj vk vr; decide +kernel)

theorem r8_probe2_excluded (vx vy vj vk vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && vr && (vx == vj)) && (vr && (!(vj == vk)))) = false := by
  first
  | grind
  | (revert vx vy vj vk vr; decide +kernel)

-- Round 9. Remove the sample premise.

theorem r9_premises_witness : ∃ vx vy vj vk vr : Bool,
    (vy && ((!vr) || (vj == vk)) && (vx == vj)) = true := by
  exact ⟨false, true, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vx vy vj vk vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj)) && (!((vj == (vx == vy)) && (vk ==
      (vx == vy))))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vx vy vj vk vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj)) && ((!(vj == vk)) && (!vr))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem r9_probe2_excluded (vx vy vj vk vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && (vx == vj)) && (vr && (!(vj == vk)))) = false := by
  first
  | grind
  | (revert vx vy vj vk vr; decide +kernel)

-- Round 10. Set the distinction premise to ¬(p ↔ q).

theorem r10_premises_witness : ∃ vx vy vj vk vp vq vr : Bool,
    (vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq))) = true := by
  exact ⟨false, true, false, false, true, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vx vy vj vk vp vq vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq))) && (!((vj == (vx ==
      vy)) && (vk == (vx == vy))))) = true := by
  exact ⟨true, true, true, false, true, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vx vy vj vk vp vq vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq))) && ((!(vj == vk)) &&
      (!vr))) = true := by
  exact ⟨true, true, true, false, true, false, false, by decide⟩

theorem r10_probe2_excluded (vx vy vj vk vp vq vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq))) && (vr && (!(vj ==
      vk)))) = false := by
  first
  | grind
  | (revert vx vy vj vk vp vq vr; decide +kernel)

-- Round 11. Test the goal (j ↔ ¬p) ∧ (k ↔ ¬q).

theorem r11_premises_witness : ∃ vx vy vj vk vp vq vr : Bool,
    (vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq))) = true := by
  exact ⟨false, true, false, false, true, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vx vy vj vk vp vq vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq))) && (!((vj == (!vp))
      && (vk == (!vq))))) = true := by
  exact ⟨false, true, false, false, true, false, false, by decide⟩

theorem r11_original_witness : ∃ vx vy vj vk vp vq vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq))) && (!((vj == (vx ==
      vy)) && (vk == (vx == vy))))) = true := by
  exact ⟨true, true, true, false, true, false, false, by decide⟩

theorem r11_probe1_witness : ∃ vx vy vj vk vp vq vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq))) && ((!(vj == vk)) &&
      (!vr))) = true := by
  exact ⟨true, true, true, false, true, false, false, by decide⟩

theorem r11_probe2_excluded (vx vy vj vk vp vq vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq))) && (vr && (!(vj ==
      vk)))) = false := by
  first
  | grind
  | (revert vx vy vj vk vp vq vr; decide +kernel)

-- Round 12. Set the orientation premise to x ↔ ¬p.

theorem r12_premises_witness : ∃ vx vy vj vk vp vq vr : Bool,
    (vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq)) && (vx == (!vp))) = true := by
  exact ⟨false, true, false, false, true, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vx vy vj vk vp vq vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq)) && (vx == (!vp))) &&
      (!((vj == (!vp)) && (vk == (!vq))))) = true := by
  exact ⟨false, true, false, false, true, false, false, by decide⟩

theorem r12_original_witness : ∃ vx vy vj vk vp vq vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq)) && (vx == (!vp))) &&
      (!((vj == (vx == vy)) && (vk == (vx == vy))))) = true := by
  exact ⟨false, true, false, true, true, false, false, by decide⟩

theorem r12_probe1_witness : ∃ vx vy vj vk vp vq vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq)) && (vx == (!vp))) &&
      ((!(vj == vk)) && (!vr))) = true := by
  exact ⟨false, true, false, true, true, false, false, by decide⟩

theorem r12_probe2_excluded (vx vy vj vk vp vq vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq)) && (vx == (!vp))) &&
      (vr && (!(vj == vk)))) = false := by
  first
  | grind
  | (revert vx vy vj vk vp vq vr; decide +kernel)

-- Round 13. Set the split premise to ¬(j ↔ k).

theorem r13_premises_witness : ∃ vx vy vj vk vp vq vr : Bool,
    (vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq)) && (vx == (!vp)) &&
      (!(vj == vk))) = true := by
  exact ⟨false, true, false, true, true, false, false, by decide⟩

theorem r13_conclusion_excluded (vx vy vj vk vp vq vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq)) && (vx == (!vp)) &&
      (!(vj == vk))) && (!((vj == (!vp)) && (vk == (!vq))))) = false := by
  first
  | grind
  | (revert vx vy vj vk vp vq vr; decide +kernel)

theorem r13_original_witness : ∃ vx vy vj vk vp vq vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq)) && (vx == (!vp)) &&
      (!(vj == vk))) && (!((vj == (vx == vy)) && (vk == (vx == vy))))) = true := by
  exact ⟨false, true, false, true, true, false, false, by decide⟩

theorem r13_probe1_witness : ∃ vx vy vj vk vp vq vr : Bool,
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq)) && (vx == (!vp)) &&
      (!(vj == vk))) && ((!(vj == vk)) && (!vr))) = true := by
  exact ⟨false, true, false, true, true, false, false, by decide⟩

theorem r13_probe2_excluded (vx vy vj vk vp vq vr : Bool) :
    ((vy && ((!vr) || (vj == vk)) && (vx == vj) && (!(vp == vq)) && (vx == (!vp)) &&
      (!(vj == vk))) && (vr && (!(vj == vk)))) = false := by
  first
  | grind
  | (revert vx vy vj vk vp vq vr; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vx vy vj vk : Bool,
    (((vj == (vx == vy)) && (vk == (vx == vy)))) = true := by
  exact ⟨true, false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vj vk vr : Bool,
    (((!(vj == vk)) && (!vr))) = true := by
  exact ⟨true, false, false, by decide⟩

theorem p2_possible : ∃ vj vk vr : Bool,
    ((!(vr && (!(vj == vk))))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vx vy vj vk vr : Bool) :
    (((vj == (vx == vy)) && (vk == (vx == vy))) && ((!(vj == vk)) && (!vr))) = false := by
  first
  | grind
  | (revert vx vy vj vk vr; decide +kernel)

theorem g_p2_possible : ∃ vx vy vj vk vr : Bool,
    (((vj == (vx == vy)) && (vk == (vx == vy))) && (!(vr && (!(vj == vk))))) = true := by
  exact ⟨true, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vj vk vr : Bool,
    ((!(vr && (!(vj == vk)))) && ((!(vj == vk)) && (!vr))) = true := by
  exact ⟨true, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vx vy vj vk vr : Bool) :
    (((vj == (vx == vy)) && (vk == (vx == vy))) && (!(vr && (!(vj == vk)))) && ((!(vj
      == vk)) && (!vr))) = false := by
  first
  | grind
  | (revert vx vy vj vk vr; decide +kernel)

end Philosophy.Tests.Boolean.OpenQuestion
