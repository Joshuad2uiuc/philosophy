module

import Init

/-!
# Sellars · The Myth of the Given

Would a trusted lamp warning change a reliable green judgment?

One green token produced reliably. A separate lamp check would warn if consulted. Warning may
mislead on this occasion. Suspension is the agent's response in that trial. The test leaves the
conditions for knowledge open.

## Boolean variables

* `vr` — reliable initial production
* `va` — check accessible
* `vw` — check would warn
* `vc` — independent evidence of diagnostic accuracy
* `vu` — agent would heed a warning
* `vs` — agent would suspend after consulting the available check
* `vg` — agent understands the lighting dependence
* `vm` — agent follows a mandatory stop instruction

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* trial — `(r ∧ (a ∧ w))`
* response — `(s ↔ ((a ∧ w) ∧ c))`

Initial goal G — `s`

* P1 (allow) — `(m ∧ (s ∧ ¬g))`
* P2 (allow) — `(a ∧ (g ∧ (¬c ∧ ¬s)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.TheGiven

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vr va vw vc vs : Bool,
    ((vr && (va && vw)) && (vs == ((va && vw) && vc))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vr va vw vc vs : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vc))) && (!vs)) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem r0_probe1_witness : ∃ vr va vw vc vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vc))) && (vm && (vs && (!vg)))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r0_probe2_witness : ∃ vr va vw vc vs vg : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vc))) && (va && (vg && ((!vc) &&
      (!vs))))) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

-- Round 1. Set the calibration premise to c.

theorem r1_premises_witness : ∃ vr va vw vc vs : Bool,
    ((vr && (va && vw)) && (vs == ((va && vw) && vc)) && vc) = true := by
  exact ⟨true, true, true, true, true, by decide⟩

theorem r1_conclusion_excluded (vr va vw vc vs : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vc)) && vc) && (!vs)) = false := by
  first
  | grind
  | (revert vr va vw vc vs; decide +kernel)

theorem r1_probe1_witness : ∃ vr va vw vc vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vc)) && vc) && (vm && (vs &&
      (!vg)))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r1_probe2_excluded (vr va vw vc vs vg : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vc)) && vc) && (va && (vg && ((!vc)
      && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vs vg; decide +kernel)

-- Round 2. Set the response premise to (s ↔ ((a ∧ w) ∧ u)).

theorem r2_premises_witness : ∃ vr va vw vc vu vs : Bool,
    ((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vr va vw vc vu vs : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc) && (!vs)) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc) && (vm && (vs &&
      (!vg)))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r2_probe2_excluded (vr va vw vc vu vs vg : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc) && (va && (vg && ((!vc)
      && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg; decide +kernel)

-- Round 3. Test the goal (s → g).

theorem r3_premises_witness : ∃ vr va vw vc vu vs : Bool,
    ((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vr va vw vc vu vs vg : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc) && (!((!vs) || vg))) = true := by
  exact ⟨true, true, true, true, true, true, false, by decide⟩

theorem r3_original_witness : ∃ vr va vw vc vu vs : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc) && (!vs)) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r3_probe1_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc) && (vm && (vs &&
      (!vg)))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r3_probe2_excluded (vr va vw vc vu vs vg : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc) && (va && (vg && ((!vc)
      && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg; decide +kernel)

-- Round 4. Set the uptake premise to (u ↔ (g ∨ m)).

theorem r4_premises_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    ((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm))) &&
      (!((!vs) || vg))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r4_original_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm))) &&
      (!vs)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r4_probe1_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm))) &&
      (vm && (vs && (!vg)))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r4_probe2_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm))) &&
      (va && (vg && ((!vc) && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

-- Round 5. Set the routine premise to ¬m.

theorem r5_premises_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    ((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm)) &&
      (!vm)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r5_conclusion_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm)) &&
      (!vm)) && (!((!vs) || vg))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

theorem r5_original_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm)) &&
      (!vm)) && (!vs)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r5_probe1_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm)) &&
      (!vm)) && (vm && (vs && (!vg)))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

theorem r5_probe2_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm)) &&
      (!vm)) && (va && (vg && ((!vc) && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

-- Round 6. Test the goal (g → s).

theorem r6_premises_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    ((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm)) &&
      (!vm)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r6_conclusion_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm)) &&
      (!vm)) && (!((!vg) || vs))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

theorem r6_original_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm)) &&
      (!vm)) && (!vs)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r6_probe1_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm)) &&
      (!vm)) && (vm && (vs && (!vg)))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

theorem r6_probe2_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && (vu == (vg || vm)) &&
      (!vm)) && (va && (vg && ((!vc) && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

-- Round 7. Set the uptake premise to (u → (g ∨ m)).

theorem r7_premises_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    ((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))
      && (!vm)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))
      && (!vm)) && (!((!vg) || vs))) = true := by
  exact ⟨true, true, true, true, false, false, true, false, by decide⟩

theorem r7_original_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))
      && (!vm)) && (!vs)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r7_probe1_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))
      && (!vm)) && (vm && (vs && (!vg)))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

theorem r7_probe2_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))
      && (!vm)) && (va && (vg && ((!vc) && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

-- Round 8. Remove the routine premise.

theorem r8_premises_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    ((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)))
      && (!((!vg) || vs))) = true := by
  exact ⟨true, true, true, true, false, false, true, false, by decide⟩

theorem r8_original_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)))
      && (!vs)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r8_probe1_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)))
      && (vm && (vs && (!vg)))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r8_probe2_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)))
      && (va && (vg && ((!vc) && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

-- Round 9. Set the policy premise to ((g ∧ c) → u).

theorem r9_premises_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    ((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))
      && ((!(vg && vc)) || vu)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))
      && ((!(vg && vc)) || vu)) && (!((!vg) || vs))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

theorem r9_original_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))
      && ((!(vg && vc)) || vu)) && (!vs)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))
      && ((!(vg && vc)) || vu)) && (vm && (vs && (!vg)))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r9_probe2_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && (va && vw)) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm))
      && ((!(vg && vc)) || vu)) && (va && (vg && ((!vc) && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

-- Round 10. Set the trial premise to (r ∧ w).

theorem r10_premises_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    ((vr && vw) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)) && ((!(vg
      && vc)) || vu)) = true := by
  exact ⟨true, false, true, true, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && vw) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)) &&
      ((!(vg && vc)) || vu)) && (!((!vg) || vs))) = true := by
  exact ⟨true, false, true, true, true, false, true, false, by decide⟩

theorem r10_original_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && vw) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)) &&
      ((!(vg && vc)) || vu)) && (!vs)) = true := by
  exact ⟨true, false, true, true, false, false, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && vw) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)) &&
      ((!(vg && vc)) || vu)) && (vm && (vs && (!vg)))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r10_probe2_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && vw) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)) &&
      ((!(vg && vc)) || vu)) && (va && (vg && ((!vc) && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

-- Round 11. Test the goal ((a ∧ g) → s).

theorem r11_premises_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    ((vr && vw) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)) && ((!(vg
      && vc)) || vu)) = true := by
  exact ⟨true, false, true, true, false, false, false, false, by decide⟩

theorem r11_conclusion_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && vw) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)) &&
      ((!(vg && vc)) || vu)) && (!((!(va && vg)) || vs))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

theorem r11_original_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && vw) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)) &&
      ((!(vg && vc)) || vu)) && (!vs)) = true := by
  exact ⟨true, false, true, true, false, false, false, false, by decide⟩

theorem r11_probe1_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && vw) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)) &&
      ((!(vg && vc)) || vu)) && (vm && (vs && (!vg)))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r11_probe2_excluded (vr va vw vc vu vs vg vm : Bool) :
    (((vr && vw) && (vs == ((va && vw) && vu)) && vc && ((!vu) || (vg || vm)) &&
      ((!(vg && vc)) || vu)) && (va && (vg && ((!vc) && (!vs))))) = false := by
  first
  | grind
  | (revert vr va vw vc vu vs vg vm; decide +kernel)

-- Round 12. Remove the calibration premise.

theorem r12_premises_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    ((vr && vw) && (vs == ((va && vw) && vu)) && ((!vu) || (vg || vm)) && ((!(vg &&
      vc)) || vu)) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && vw) && (vs == ((va && vw) && vu)) && ((!vu) || (vg || vm)) && ((!(vg &&
      vc)) || vu)) && (!((!(va && vg)) || vs))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r12_original_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && vw) && (vs == ((va && vw) && vu)) && ((!vu) || (vg || vm)) && ((!(vg &&
      vc)) || vu)) && (!vs)) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r12_probe1_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && vw) && (vs == ((va && vw) && vu)) && ((!vu) || (vg || vm)) && ((!(vg &&
      vc)) || vu)) && (vm && (vs && (!vg)))) = true := by
  exact ⟨true, true, true, false, true, true, false, true, by decide⟩

theorem r12_probe2_witness : ∃ vr va vw vc vu vs vg vm : Bool,
    (((vr && vw) && (vs == ((va && vw) && vu)) && ((!vu) || (vg || vm)) && ((!(vg &&
      vc)) || vu)) && (va && (vg && ((!vc) && (!vs))))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vs : Bool,
    (vs) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vs vg vm : Bool,
    ((vm && (vs && (!vg)))) = true := by
  exact ⟨true, false, true, by decide⟩

theorem p2_for_p2_possible : ∃ va vc vs vg : Bool,
    ((va && (vg && ((!vc) && (!vs))))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem g_p1_for_p1_possible : ∃ vs vg vm : Bool,
    (vs && (vm && (vs && (!vg)))) = true := by
  exact ⟨true, false, true, by decide⟩

theorem g_p2_for_p2_impossible (va vc vs vg : Bool) :
    (vs && (va && (vg && ((!vc) && (!vs))))) = false := by
  first
  | grind
  | (revert va vc vs vg; decide +kernel)

theorem p1_p2_for_p1_possible : ∃ vs vg vm : Bool,
    ((vm && (vs && (!vg)))) = true := by
  exact ⟨true, false, true, by decide⟩

theorem p1_p2_for_p2_possible : ∃ va vc vs vg : Bool,
    ((va && (vg && ((!vc) && (!vs))))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vs vg vm : Bool,
    (vs && (vm && (vs && (!vg)))) = true := by
  exact ⟨true, false, true, by decide⟩

theorem g_p1_p2_for_p2_impossible (va vc vs vg : Bool) :
    (vs && (va && (vg && ((!vc) && (!vs))))) = false := by
  first
  | grind
  | (revert va vc vs vg; decide +kernel)

end Philosophy.Tests.Boolean.TheGiven
