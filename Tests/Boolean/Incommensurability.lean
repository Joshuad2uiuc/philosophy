module

import Init

/-!
# Kuhn · Scientific incommensurability

Can a planet manual preserve a contrast as well as its examples?

One novel body in one application. The source takes wandering bodies and fixed stars to exclude
each other. Permission to combine the proposed expressions concerns the target rules across
applications, beyond this body's classification.

## Boolean variables

* `va` — old wanderer
* `vb` — old fixed star
* `vc` — first rendering applies
* `vd` — second rendering applies
* `ve` — target permits combining both on some body
* `vf` — both renderings are primitive kinds
* `vg` — renderings listed under different headings on the chart
* `vh` — application cue available

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* old — `¬(a ∧ b)`
* planet — `(a ↔ c)`
* star — `(b ↔ d)`
* license — `((c ∧ d) → e)`

Initial goal G — `¬(c ∧ d)`

* P1 (allow) — `((a ∧ ¬b) ∧ ((c ∧ ¬d) ∧ e))`
* P2 (forbid) — `((f ∧ g) ∧ e)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Incommensurability

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve : Bool,
    ((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve)) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r0_conclusion_excluded (va vb vc vd ve : Bool) :
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve)) && (!(!(vc
      && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve; decide +kernel)

theorem r0_probe1_witness : ∃ va vb vc vd ve : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve)) && ((va &&
      (!vb)) && ((vc && (!vd)) && ve))) = true := by
  exact ⟨true, false, true, false, true, by decide⟩

theorem r0_probe2_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve)) && ((vf &&
      vg) && ve)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

-- Round 1. Test the goal ¬e.

theorem r1_premises_witness : ∃ va vb vc vd ve : Bool,
    ((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve)) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve)) && (!(!ve))) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem r1_original_excluded (va vb vc vd ve : Bool) :
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve)) && (!(!(vc
      && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve; decide +kernel)

theorem r1_probe1_witness : ∃ va vb vc vd ve : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve)) && ((va &&
      (!vb)) && ((vc && (!vd)) && ve))) = true := by
  exact ⟨true, false, true, false, true, by decide⟩

theorem r1_probe2_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve)) && ((vf &&
      vg) && ve)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

-- Round 2. Set the status premise to f.

theorem r2_premises_witness : ∃ va vb vc vd ve vf : Bool,
    ((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf) &&
      (!(!ve))) = true := by
  exact ⟨false, false, false, false, true, true, by decide⟩

theorem r2_original_excluded (va vb vc vd ve vf : Bool) :
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf) &&
      (!(!(vc && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r2_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf) &&
      ((va && (!vb)) && ((vc && (!vd)) && ve))) = true := by
  exact ⟨true, false, true, false, true, true, by decide⟩

theorem r2_probe2_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf) &&
      ((vf && vg) && ve)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

-- Round 3. Set the branches premise to g.

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf && vg) = true := by
  exact ⟨false, false, false, false, false, true, true, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf && vg)
      && (!(!ve))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r3_original_excluded (va vb vc vd ve vf vg : Bool) :
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf && vg)
      && (!(!(vc && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r3_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf && vg)
      && ((va && (!vb)) && ((vc && (!vd)) && ve))) = true := by
  exact ⟨true, false, true, false, true, true, true, by decide⟩

theorem r3_probe2_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf && vg)
      && ((vf && vg) && ve)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

-- Round 4. Set the rule premise to ((f ∧ g) → ¬e).

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf && vg &&
      ((!(vf && vg)) || (!ve))) = true := by
  exact ⟨false, false, false, false, false, true, true, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf && vg
      && ((!(vf && vg)) || (!ve))) && (!(!ve))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r4_original_excluded (va vb vc vd ve vf vg : Bool) :
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf && vg
      && ((!(vf && vg)) || (!ve))) && (!(!(vc && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r4_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf && vg
      && ((!(vf && vg)) || (!ve))) && ((va && (!vb)) && ((vc && (!vd)) && ve))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r4_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vf && vg
      && ((!(vf && vg)) || (!ve))) && ((vf && vg) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 5. Remove the status premise.

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vg &&
      ((!(vf && vg)) || (!ve))) = true := by
  exact ⟨false, false, false, false, false, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vg &&
      ((!(vf && vg)) || (!ve))) && (!(!ve))) = true := by
  exact ⟨false, false, false, false, true, false, true, by decide⟩

theorem r5_original_excluded (va vb vc vd ve vf vg : Bool) :
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vg &&
      ((!(vf && vg)) || (!ve))) && (!(!(vc && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r5_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vg &&
      ((!(vf && vg)) || (!ve))) && ((va && (!vb)) && ((vc && (!vd)) && ve))) = true := by
  exact ⟨true, false, true, false, true, false, true, by decide⟩

theorem r5_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    (((!(va && vb)) && (va == vc) && (vb == vd) && ((!(vc && vd)) || ve) && vg &&
      ((!(vf && vg)) || (!ve))) && ((vf && vg) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 6. Set the planet premise to (h → (a ↔ c)).

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!(vf && vg)) || (!ve))) = true := by
  exact ⟨false, false, false, false, false, false, true, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!(vf && vg)) || (!ve))) && (!(!ve))) = true := by
  exact ⟨false, false, false, false, true, false, true, false, by decide⟩

theorem r6_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!(vf && vg)) || (!ve))) && (!(!(vc && vd)))) = true := by
  exact ⟨false, true, true, true, true, false, true, false, by decide⟩

theorem r6_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!(vf && vg)) || (!ve))) && ((va && (!vb)) && ((vc && (!vd)) && ve))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r6_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!(vf && vg)) || (!ve))) && ((vf && vg) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 7. Test the goal ((a ↔ c) ∧ ¬e).

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!(vf && vg)) || (!ve))) = true := by
  exact ⟨false, false, false, false, false, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!(vf && vg)) || (!ve))) && (!((va == vc) && (!ve)))) = true := by
  exact ⟨true, false, false, false, false, false, true, false, by decide⟩

theorem r7_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!(vf && vg)) || (!ve))) && (!(!(vc && vd)))) = true := by
  exact ⟨false, true, true, true, true, false, true, false, by decide⟩

theorem r7_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!(vf && vg)) || (!ve))) && ((va && (!vb)) && ((vc && (!vd)) && ve))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r7_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!(vf && vg)) || (!ve))) && ((vf && vg) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 8. Set the rule premise to (g → ¬e).

theorem r8_premises_witness : ∃ va vb vc vd ve vg vh : Bool,
    ((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!vg) || (!ve))) = true := by
  exact ⟨false, false, false, false, false, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd ve vg vh : Bool,
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!vg) || (!ve))) && (!((va == vc) && (!ve)))) = true := by
  exact ⟨true, false, false, false, false, true, false, by decide⟩

theorem r8_original_excluded (va vb vc vd ve vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!vg) || (!ve))) && (!(!(vc && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vg vh; decide +kernel)

theorem r8_probe1_excluded (va vb vc vd ve vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!vg) || (!ve))) && ((va && (!vb)) && ((vc && (!vd)) && ve))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vg vh; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!vg) || (!ve))) && ((vf && vg) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 9. Set the cue premise to h.

theorem r9_premises_witness : ∃ va vb vc vd ve vg vh : Bool,
    ((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!vg) || (!ve)) && vh) = true := by
  exact ⟨false, false, false, false, false, true, true, by decide⟩

theorem r9_conclusion_excluded (va vb vc vd ve vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!vg) || (!ve)) && vh) && (!((va == vc) && (!ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vg vh; decide +kernel)

theorem r9_original_excluded (va vb vc vd ve vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!vg) || (!ve)) && vh) && (!(!(vc && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vg vh; decide +kernel)

theorem r9_probe1_excluded (va vb vc vd ve vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!vg) || (!ve)) && vh) && ((va && (!vb)) && ((vc && (!vd)) && ve))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vg vh; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      vg && ((!vg) || (!ve)) && vh) && ((vf && vg) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 10. Set the branches premise to (f → g).

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      ((!vf) || vg) && ((!vg) || (!ve)) && vh) = true := by
  exact ⟨false, false, false, false, false, false, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      ((!vf) || vg) && ((!vg) || (!ve)) && vh) && (!((va == vc) && (!ve)))) = true := by
  exact ⟨false, false, false, false, true, false, false, true, by decide⟩

theorem r10_original_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      ((!vf) || vg) && ((!vg) || (!ve)) && vh) && (!(!(vc && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r10_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      ((!vf) || vg) && ((!vg) || (!ve)) && vh) && ((va && (!vb)) && ((vc && (!vd)) &&
      ve))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r10_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      ((!vf) || vg) && ((!vg) || (!ve)) && vh) && ((vf && vg) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 11. Set the status premise to f.

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      ((!vf) || vg) && ((!vg) || (!ve)) && vh && vf) = true := by
  exact ⟨false, false, false, false, false, true, true, true, by decide⟩

theorem r11_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      ((!vf) || vg) && ((!vg) || (!ve)) && vh && vf) && (!((va == vc) && (!ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r11_original_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      ((!vf) || vg) && ((!vg) || (!ve)) && vh && vf) && (!(!(vc && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r11_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      ((!vf) || vg) && ((!vg) || (!ve)) && vh && vf) && ((va && (!vb)) && ((vc &&
      (!vd)) && ve))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((!(va && vb)) && ((!vh) || (va == vc)) && (vb == vd) && ((!(vc && vd)) || ve) &&
      ((!vf) || vg) && ((!vg) || (!ve)) && vh && vf) && ((vf && vg) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vc vd : Bool,
    ((!(vc && vd))) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd ve : Bool,
    (((va && (!vb)) && ((vc && (!vd)) && ve))) = true := by
  exact ⟨true, false, true, false, true, by decide⟩

theorem p2_possible : ∃ ve vf vg : Bool,
    ((!((vf && vg) && ve))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vd ve : Bool,
    ((!(vc && vd)) && ((va && (!vb)) && ((vc && (!vd)) && ve))) = true := by
  exact ⟨true, false, true, false, true, by decide⟩

theorem g_p2_possible : ∃ vc vd ve vf vg : Bool,
    ((!(vc && vd)) && (!((vf && vg) && ve))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd ve vf vg : Bool,
    ((!((vf && vg) && ve)) && ((va && (!vb)) && ((vc && (!vd)) && ve))) = true := by
  exact ⟨true, false, true, false, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vd ve vf vg : Bool,
    ((!(vc && vd)) && (!((vf && vg) && ve)) && ((va && (!vb)) && ((vc && (!vd)) &&
      ve))) = true := by
  exact ⟨true, false, true, false, true, false, false, by decide⟩

end Philosophy.Tests.Boolean.Incommensurability
