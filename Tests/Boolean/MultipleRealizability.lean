module

import Init

/-!
# Putnam · Multiple realizability

Which recalibration defeats every score-only classifier?

Each row assigns alarm or quiet to each score from zero through five. Mammal quiet and alarm
score zero and two. Mollusc quiet and alarm start at one and three, then shift together. A
threshold requires upward closure. No claim identifies an alarm biologically with pain.

## Boolean variables

* `va` — zero marked alarm
* `vb` — one marked alarm
* `vc` — two marked alarm
* `vd` — three marked alarm
* `ve` — four marked alarm
* `vf` — five marked alarm

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* mammal — `¬a ∧ c`
* order — `(((a → b) ∧ (b → c)) ∧ ((c → d) ∧ (d → e))) ∧ (e → f)`
* start — `¬b`

Initial goal G — `d ∧ f`

* P1 (forbid) — `¬c ∧ e`
* P2 (allow) — `(¬a ∧ c) ∧ (¬d ∧ f)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.MultipleRealizability

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf)) && (!vb)) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r0_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf)) && (!vb)) && (!(vd && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r0_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf)) && (!vb)) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r0_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf)) && (!vb)) && (((!va) && vc) && ((!vd) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 1. Test the goal ¬c ∧ e.

theorem r1_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf)) && (!vb)) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf)) && (!vb)) && (!((!vc) && ve))) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r1_original_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf)) && (!vb)) && (!(vd && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r1_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf)) && (!vb)) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r1_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf)) && (!vb)) && (((!va) && vc) && ((!vd) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 2. Remove the start premise.

theorem r2_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf))) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf))) && (!((!vc) && ve))) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r2_original_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf))) && (!(vd && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r2_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf))) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r2_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) && ((!vd)
      || ve))) && ((!ve) || vf))) && (((!va) && vc) && ((!vd) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 3. Remove the order premise.

theorem r3_premises_witness : ∃ va vc : Bool,
    (((!va) && vc)) = true := by
  exact ⟨false, true, by decide⟩

theorem r3_conclusion_witness : ∃ va vc ve : Bool,
    ((((!va) && vc)) && (!((!vc) && ve))) = true := by
  exact ⟨false, true, false, by decide⟩

theorem r3_original_witness : ∃ va vc vd vf : Bool,
    ((((!va) && vc)) && (!(vd && vf))) = true := by
  exact ⟨false, true, false, false, by decide⟩

theorem r3_probe1_excluded (va vc ve : Bool) :
    ((((!va) && vc)) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vc ve; decide +kernel)

theorem r3_probe2_witness : ∃ va vc vd vf : Bool,
    ((((!va) && vc)) && (((!va) && vc) && ((!vd) && vf))) = true := by
  exact ⟨false, true, false, true, by decide⟩

-- Round 4. Test the goal c ∨ ¬e.

theorem r4_premises_witness : ∃ va vc : Bool,
    (((!va) && vc)) = true := by
  exact ⟨false, true, by decide⟩

theorem r4_conclusion_excluded (va vc ve : Bool) :
    ((((!va) && vc)) && (!(vc || (!ve)))) = false := by
  first
  | grind
  | (revert va vc ve; decide +kernel)

theorem r4_original_witness : ∃ va vc vd vf : Bool,
    ((((!va) && vc)) && (!(vd && vf))) = true := by
  exact ⟨false, true, false, false, by decide⟩

theorem r4_probe1_excluded (va vc ve : Bool) :
    ((((!va) && vc)) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vc ve; decide +kernel)

theorem r4_probe2_witness : ∃ va vc vd vf : Bool,
    ((((!va) && vc)) && (((!va) && vc) && ((!vd) && vf))) = true := by
  exact ⟨false, true, false, true, by decide⟩

-- Round 5. Test the goal ¬d ∧ f.

theorem r5_premises_witness : ∃ va vc : Bool,
    (((!va) && vc)) = true := by
  exact ⟨false, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vc vd vf : Bool,
    ((((!va) && vc)) && (!((!vd) && vf))) = true := by
  exact ⟨false, true, false, false, by decide⟩

theorem r5_original_witness : ∃ va vc vd vf : Bool,
    ((((!va) && vc)) && (!(vd && vf))) = true := by
  exact ⟨false, true, false, false, by decide⟩

theorem r5_probe1_excluded (va vc ve : Bool) :
    ((((!va) && vc)) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vc ve; decide +kernel)

theorem r5_probe2_witness : ∃ va vc vd vf : Bool,
    ((((!va) && vc)) && (((!va) && vc) && ((!vd) && vf))) = true := by
  exact ⟨false, true, false, true, by decide⟩

-- Round 6. Set the high premise to f.

theorem r6_premises_witness : ∃ va vc vf : Bool,
    (((!va) && vc) && vf) = true := by
  exact ⟨false, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vc vd vf : Bool,
    ((((!va) && vc) && vf) && (!((!vd) && vf))) = true := by
  exact ⟨false, true, true, true, by decide⟩

theorem r6_original_witness : ∃ va vc vd vf : Bool,
    ((((!va) && vc) && vf) && (!(vd && vf))) = true := by
  exact ⟨false, true, false, true, by decide⟩

theorem r6_probe1_excluded (va vc ve vf : Bool) :
    ((((!va) && vc) && vf) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vc ve vf; decide +kernel)

theorem r6_probe2_witness : ∃ va vc vd vf : Bool,
    ((((!va) && vc) && vf) && (((!va) && vc) && ((!vd) && vf))) = true := by
  exact ⟨false, true, false, true, by decide⟩

-- Round 7. Set the order premise to (((a → b) ∧ (b → c)) ∧ ((c → d) ∧ (d → e))) ∧ (e → f).

theorem r7_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((!va) && vc) && vf && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) &&
      ((!vd) || ve))) && ((!ve) || vf))) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && vf && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) &&
      ((!vd) || ve))) && ((!ve) || vf))) && (!((!vd) && vf))) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r7_original_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) &&
      ((!vd) || ve))) && ((!ve) || vf))) && (!(vd && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r7_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) &&
      ((!vd) || ve))) && ((!ve) || vf))) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) &&
      ((!vd) || ve))) && ((!ve) || vf))) && (((!va) && vc) && ((!vd) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 8. Test the goal d ∧ f.

theorem r8_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((!va) && vc) && vf && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) &&
      ((!vd) || ve))) && ((!ve) || vf))) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) &&
      ((!vd) || ve))) && ((!ve) || vf))) && (!(vd && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r8_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) &&
      ((!vd) || ve))) && ((!ve) || vf))) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((((!va) || vb) && ((!vb) || vc)) && (((!vc) || vd) &&
      ((!vd) || ve))) && ((!ve) || vf))) && (((!va) && vc) && ((!vd) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 9. Set the order premise to (a → b) ∧ (e → f).

theorem r9_premises_witness : ∃ va vb vc ve vf : Bool,
    (((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf))) = true := by
  exact ⟨false, false, true, false, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf))) && (!(vd && vf))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

theorem r9_probe1_excluded (va vb vc ve vf : Bool) :
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf))) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vb vc ve vf; decide +kernel)

theorem r9_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf))) && (((!va) && vc) &&
      ((!vd) && vf))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

-- Round 10. Set the sparseness premise to ¬((c ∧ d) ∨ (e ∧ f)).

theorem r10_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && (!(vd && vf))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

theorem r10_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r10_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && (((!va) && vc) && ((!vd) && vf))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

-- Round 11. Test the goal ¬d ∧ f.

theorem r11_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

theorem r11_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && (!((!vd) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r11_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && (!(vd && vf))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

theorem r11_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r11_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && (((!va) && vc) && ((!vd) && vf))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

-- Round 12. Test the goal (¬c ∧ e) ∨ (¬d ∧ f).

theorem r12_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

theorem r12_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && (!(((!vc) && ve) || ((!vd) && vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r12_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && (!(vd && vf))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

theorem r12_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r12_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && vf && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve
      && vf)))) && (((!va) && vc) && ((!vd) && vf))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

-- Round 13. Remove the high premise.

theorem r13_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((!va) && vc) && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve &&
      vf)))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem r13_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve &&
      vf)))) && (!(((!vc) && ve) || ((!vd) && vf)))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem r13_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve &&
      vf)))) && (!(vd && vf))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem r13_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((!va) && vc) && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve &&
      vf)))) && ((!vc) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r13_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((!va) && vc) && (((!va) || vb) && ((!ve) || vf)) && (!((vc && vd) || (ve &&
      vf)))) && (((!va) && vc) && ((!vd) && vf))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vd vf : Bool,
    ((vd && vf)) = true := by
  exact ⟨true, true, by decide⟩

theorem p1_possible : ∃ vc ve : Bool,
    ((!((!vc) && ve))) = true := by
  exact ⟨false, false, by decide⟩

theorem p2_for_p2_possible : ∃ va vc vd vf : Bool,
    ((((!va) && vc) && ((!vd) && vf))) = true := by
  exact ⟨false, true, false, true, by decide⟩

theorem g_p1_possible : ∃ vc vd ve vf : Bool,
    ((vd && vf) && (!((!vc) && ve))) = true := by
  exact ⟨false, true, false, true, by decide⟩

theorem g_p2_for_p2_impossible (va vc vd vf : Bool) :
    ((vd && vf) && (((!va) && vc) && ((!vd) && vf))) = false := by
  first
  | grind
  | (revert va vc vd vf; decide +kernel)

theorem p1_p2_for_p2_possible : ∃ va vc vd ve vf : Bool,
    ((!((!vc) && ve)) && (((!va) && vc) && ((!vd) && vf))) = true := by
  exact ⟨false, true, false, false, true, by decide⟩

theorem g_p1_p2_for_p2_impossible (va vc vd ve vf : Bool) :
    ((vd && vf) && (!((!vc) && ve)) && (((!va) && vc) && ((!vd) && vf))) = false := by
  first
  | grind
  | (revert va vc vd ve vf; decide +kernel)

end Philosophy.Tests.Boolean.MultipleRealizability
