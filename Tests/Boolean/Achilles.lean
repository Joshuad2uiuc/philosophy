module

import Init

/-!
# Zeno · Achilles and the tortoise

After meeting, must Achilles stay ahead?

Assume that if the speed bounds hold through the limit of the scheduled race, the runners meet
there. Compare their positions over the next two unit intervals. In each interval each runner
has constant speed 1 (fast) or 1/2 (slow).

## Boolean variables

* `vc` — both speed bounds extend through limit
* `vm` — meeting at limit
* `va` — Achilles fast in interval one
* `vb` — Achilles fast in interval two
* `vt` — tortoise fast in interval one
* `vu` — tortoise fast in interval two

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* convergence — `c → m`
* bound — `c`

Initial goal G — `m`

* P1 (allow) — `((c ∧ m) ∧ ((a ∧ ¬t) ∧ (¬b ∧ u)))`
* P2 (allow) — `((c ∧ m) ∧ ((a ↔ t) ∧ (b ∧ ¬u)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Achilles

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vc vm : Bool,
    (((!vc) || vm) && vc) = true := by
  exact ⟨true, true, by decide⟩

theorem r0_conclusion_excluded (vc vm : Bool) :
    ((((!vc) || vm) && vc) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm; decide +kernel)

theorem r0_probe1_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc) && ((vc && vm) && ((va && (!vt)) && ((!vb) && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r0_probe2_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc) && ((vc && vm) && ((va == vt) && (vb && (!vu))))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

-- Round 1. Test the goal (m ∧ (a ∧ ¬t)).

theorem r1_premises_witness : ∃ vc vm : Bool,
    (((!vc) || vm) && vc) = true := by
  exact ⟨true, true, by decide⟩

theorem r1_conclusion_witness : ∃ vc vm va vt : Bool,
    ((((!vc) || vm) && vc) && (!(vm && (va && (!vt))))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem r1_original_excluded (vc vm : Bool) :
    ((((!vc) || vm) && vc) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm; decide +kernel)

theorem r1_probe1_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc) && ((vc && vm) && ((va && (!vt)) && ((!vb) && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r1_probe2_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc) && ((vc && vm) && ((va == vt) && (vb && (!vu))))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

-- Round 2. Set the pace premise to a.

theorem r2_premises_witness : ∃ vc vm va : Bool,
    (((!vc) || vm) && vc && va) = true := by
  exact ⟨true, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ vc vm va vt : Bool,
    ((((!vc) || vm) && vc && va) && (!(vm && (va && (!vt))))) = true := by
  exact ⟨true, true, true, true, by decide⟩

theorem r2_original_excluded (vc vm va : Bool) :
    ((((!vc) || vm) && vc && va) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va; decide +kernel)

theorem r2_probe1_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && va) && ((vc && vm) && ((va && (!vt)) && ((!vb) && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r2_probe2_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && va) && ((vc && vm) && ((va == vt) && (vb && (!vu))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

-- Round 3. Set the first premise to ¬t.

theorem r3_premises_witness : ∃ vc vm va vt : Bool,
    (((!vc) || vm) && vc && va && (!vt)) = true := by
  exact ⟨true, true, true, false, by decide⟩

theorem r3_conclusion_excluded (vc vm va vt : Bool) :
    ((((!vc) || vm) && vc && va && (!vt)) && (!(vm && (va && (!vt))))) = false := by
  first
  | grind
  | (revert vc vm va vt; decide +kernel)

theorem r3_original_excluded (vc vm va vt : Bool) :
    ((((!vc) || vm) && vc && va && (!vt)) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va vt; decide +kernel)

theorem r3_probe1_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && va && (!vt)) && ((vc && vm) && ((va && (!vt)) && ((!vb)
      && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r3_probe2_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && va && (!vt)) && ((vc && vm) && ((va == vt) && (vb &&
      (!vu))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

-- Round 4. Test the goal ((m ∧ (a ∧ ¬t)) ∧ (b ∨ ¬u)).

theorem r4_premises_witness : ∃ vc vm va vt : Bool,
    (((!vc) || vm) && vc && va && (!vt)) = true := by
  exact ⟨true, true, true, false, by decide⟩

theorem r4_conclusion_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && va && (!vt)) && (!((vm && (va && (!vt))) && (vb ||
      (!vu))))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r4_original_excluded (vc vm va vt : Bool) :
    ((((!vc) || vm) && vc && va && (!vt)) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va vt; decide +kernel)

theorem r4_probe1_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && va && (!vt)) && ((vc && vm) && ((va && (!vt)) && ((!vb)
      && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r4_probe2_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && va && (!vt)) && ((vc && vm) && ((va == vt) && (vb &&
      (!vu))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

-- Round 5. Set the second premise to u.

theorem r5_premises_witness : ∃ vc vm va vt vu : Bool,
    (((!vc) || vm) && vc && va && (!vt) && vu) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && va && (!vt) && vu) && (!((vm && (va && (!vt))) && (vb ||
      (!vu))))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r5_original_excluded (vc vm va vt vu : Bool) :
    ((((!vc) || vm) && vc && va && (!vt) && vu) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va vt vu; decide +kernel)

theorem r5_probe1_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && va && (!vt) && vu) && ((vc && vm) && ((va && (!vt)) &&
      ((!vb) && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r5_probe2_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && va && (!vt) && vu) && ((vc && vm) && ((va == vt) && (vb
      && (!vu))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

-- Round 6. Set the pace premise to (a ∧ ¬b).

theorem r6_premises_witness : ∃ vc vm va vb vt vu : Bool,
    (((!vc) || vm) && vc && (va && (!vb)) && (!vt) && vu) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && (va && (!vb)) && (!vt) && vu) && (!((vm && (va && (!vt)))
      && (vb || (!vu))))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r6_original_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && (!vb)) && (!vt) && vu) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r6_probe1_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && (va && (!vb)) && (!vt) && vu) && ((vc && vm) && ((va &&
      (!vt)) && ((!vb) && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r6_probe2_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && (!vb)) && (!vt) && vu) && ((vc && vm) && ((va ==
      vt) && (vb && (!vu))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

-- Round 7. Test the goal (m ∧ ((a ∧ ¬t) ∨ ((a ↔ t) ∧ (b ∧ ¬u)))).

theorem r7_premises_witness : ∃ vc vm va vb vt vu : Bool,
    (((!vc) || vm) && vc && (va && (!vb)) && (!vt) && vu) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r7_conclusion_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && (!vb)) && (!vt) && vu) && (!(vm && ((va && (!vt))
      || ((va == vt) && (vb && (!vu))))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r7_original_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && (!vb)) && (!vt) && vu) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r7_probe1_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && (va && (!vb)) && (!vt) && vu) && ((vc && vm) && ((va &&
      (!vt)) && ((!vb) && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r7_probe2_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && (!vb)) && (!vt) && vu) && ((vc && vm) && ((va ==
      vt) && (vb && (!vu))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

-- Round 8. Set the first premise to t.

theorem r8_premises_witness : ∃ vc vm va vb vt vu : Bool,
    (((!vc) || vm) && vc && (va && (!vb)) && vt && vu) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && (va && (!vb)) && vt && vu) && (!(vm && ((va && (!vt)) ||
      ((va == vt) && (vb && (!vu))))))) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

theorem r8_original_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && (!vb)) && vt && vu) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r8_probe1_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && (!vb)) && vt && vu) && ((vc && vm) && ((va &&
      (!vt)) && ((!vb) && vu)))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r8_probe2_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && (!vb)) && vt && vu) && ((vc && vm) && ((va == vt)
      && (vb && (!vu))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

-- Round 9. Set the pace premise to (a ∧ b).

theorem r9_premises_witness : ∃ vc vm va vb vt vu : Bool,
    (((!vc) || vm) && vc && (va && vb) && vt && vu) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && (va && vb) && vt && vu) && (!(vm && ((va && (!vt)) ||
      ((va == vt) && (vb && (!vu))))))) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

theorem r9_original_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && vt && vu) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r9_probe1_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && vt && vu) && ((vc && vm) && ((va && (!vt))
      && ((!vb) && vu)))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r9_probe2_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && vt && vu) && ((vc && vm) && ((va == vt) &&
      (vb && (!vu))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

-- Round 10. Set the second premise to ¬u.

theorem r10_premises_witness : ∃ vc vm va vb vt vu : Bool,
    (((!vc) || vm) && vc && (va && vb) && vt && (!vu)) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r10_conclusion_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && vt && (!vu)) && (!(vm && ((va && (!vt)) ||
      ((va == vt) && (vb && (!vu))))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r10_original_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && vt && (!vu)) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r10_probe1_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && vt && (!vu)) && ((vc && vm) && ((va &&
      (!vt)) && ((!vb) && vu)))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r10_probe2_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && (va && vb) && vt && (!vu)) && ((vc && vm) && ((va == vt)
      && (vb && (!vu))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

-- Round 11. Test the goal ((m ∧ (a ∧ ¬t)) ∧ (b ∨ ¬u)).

theorem r11_premises_witness : ∃ vc vm va vb vt vu : Bool,
    (((!vc) || vm) && vc && (va && vb) && vt && (!vu)) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && (va && vb) && vt && (!vu)) && (!((vm && (va && (!vt))) &&
      (vb || (!vu))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r11_original_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && vt && (!vu)) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r11_probe1_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && vt && (!vu)) && ((vc && vm) && ((va &&
      (!vt)) && ((!vb) && vu)))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r11_probe2_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && vc && (va && vb) && vt && (!vu)) && ((vc && vm) && ((va == vt)
      && (vb && (!vu))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

-- Round 12. Set the first premise to ¬t.

theorem r12_premises_witness : ∃ vc vm va vb vt vu : Bool,
    (((!vc) || vm) && vc && (va && vb) && (!vt) && (!vu)) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r12_conclusion_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && (!vt) && (!vu)) && (!((vm && (va && (!vt)))
      && (vb || (!vu))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r12_original_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && (!vt) && (!vu)) && (!vm)) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r12_probe1_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && (!vt) && (!vu)) && ((vc && vm) && ((va &&
      (!vt)) && ((!vb) && vu)))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r12_probe2_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && vc && (va && vb) && (!vt) && (!vu)) && ((vc && vm) && ((va ==
      vt) && (vb && (!vu))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

-- Round 13. Remove the bound premise.

theorem r13_premises_witness : ∃ vc vm va vb vt vu : Bool,
    (((!vc) || vm) && (va && vb) && (!vt) && (!vu)) = true := by
  exact ⟨false, false, true, true, false, false, by decide⟩

theorem r13_conclusion_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && (va && vb) && (!vt) && (!vu)) && (!((vm && (va && (!vt))) &&
      (vb || (!vu))))) = true := by
  exact ⟨false, false, true, true, false, false, by decide⟩

theorem r13_original_witness : ∃ vc vm va vb vt vu : Bool,
    ((((!vc) || vm) && (va && vb) && (!vt) && (!vu)) && (!vm)) = true := by
  exact ⟨false, false, true, true, false, false, by decide⟩

theorem r13_probe1_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && (va && vb) && (!vt) && (!vu)) && ((vc && vm) && ((va && (!vt))
      && ((!vb) && vu)))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

theorem r13_probe2_excluded (vc vm va vb vt vu : Bool) :
    ((((!vc) || vm) && (va && vb) && (!vt) && (!vu)) && ((vc && vm) && ((va == vt) &&
      (vb && (!vu))))) = false := by
  first
  | grind
  | (revert vc vm va vb vt vu; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vm : Bool,
    (vm) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vc vm va vb vt vu : Bool,
    (((vc && vm) && ((va && (!vt)) && ((!vb) && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem p2_for_p2_possible : ∃ vc vm va vb vt vu : Bool,
    (((vc && vm) && ((va == vt) && (vb && (!vu))))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vc vm va vb vt vu : Bool,
    (vm && ((vc && vm) && ((va && (!vt)) && ((!vb) && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem g_p2_for_p2_possible : ∃ vc vm va vb vt vu : Bool,
    (vm && ((vc && vm) && ((va == vt) && (vb && (!vu))))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vc vm va vb vt vu : Bool,
    (((vc && vm) && ((va && (!vt)) && ((!vb) && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem p1_p2_for_p2_possible : ∃ vc vm va vb vt vu : Bool,
    (((vc && vm) && ((va == vt) && (vb && (!vu))))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vc vm va vb vt vu : Bool,
    (vm && ((vc && vm) && ((va && (!vt)) && ((!vb) && vu)))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem g_p1_p2_for_p2_possible : ∃ vc vm va vb vt vu : Bool,
    (vm && ((vc && vm) && ((va == vt) && (vb && (!vu))))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

end Philosophy.Tests.Boolean.Achilles
