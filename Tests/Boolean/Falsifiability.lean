module

import Init

/-!
# Popper · Falsifiability

When does a repeated alarm establish a reproducible failure?

Two tested units and a third later unit. The primary sensor may stick on. The backup observes
unit two and may share the fault. All genuine failures trigger an alarm. Repetition here means
two actual failures under the two tested conditions.

## Boolean variables

* `va` — first failure
* `vb` — second failure
* `vc` — later failure
* `vx` — first alarm
* `vy` — second alarm
* `vz` — backup alarm
* `vf` — primary stuck on
* `vh` — backup shares the fault channel

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* readout — `(x ↔ (a ∨ f)) ∧ (y ↔ (b ∨ f))`
* backup — `z ↔ (b ∨ (h ∧ f))`
* report — `x`

Initial goal G — `(a ∨ b) ∨ c`

* P1 (allow) — `((x ∧ y) ∧ z) ∧ ((¬a ∧ ¬b) ∧ ¬c)`
* P2 (forbid) — `(z ∧ ¬h) ∧ ¬b`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Falsifiability

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && vx) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && vx)
      && (!((va || vb) || vc))) = true := by
  exact ⟨false, false, false, true, true, false, true, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && vx)
      && (((vx && vy) && vz) && (((!va) && (!vb)) && (!vc)))) = true := by
  exact ⟨false, false, false, true, true, true, true, true, by decide⟩

theorem r0_probe2_excluded (va vb vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && vx)
      && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vz vf vh; decide +kernel)

-- Round 1. Set the report premise to x ∧ y.

theorem r1_premises_witness : ∃ va vb vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy)) = true := by
  exact ⟨true, true, true, true, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy)) && (!((va || vb) || vc))) = true := by
  exact ⟨false, false, false, true, true, false, true, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy)) && (((vx && vy) && vz) && (((!va) && (!vb)) && (!vc)))) = true := by
  exact ⟨false, false, false, true, true, true, true, true, by decide⟩

theorem r1_probe2_excluded (va vb vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy)) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vz vf vh; decide +kernel)

-- Round 2. Set the crosscheck premise to z.

theorem r2_premises_witness : ∃ va vb vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz) = true := by
  exact ⟨true, true, true, true, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz) && (!((va || vb) || vc))) = true := by
  exact ⟨false, false, false, true, true, true, true, true, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz) && (((vx && vy) && vz) && (((!va) && (!vb)) && (!vc)))) = true := by
  exact ⟨false, false, false, true, true, true, true, true, by decide⟩

theorem r2_probe2_excluded (va vb vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vz vf vh; decide +kernel)

-- Round 3. Set the separate premise to ¬h.

theorem r3_premises_witness : ∃ va vb vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh)) = true := by
  exact ⟨true, true, true, true, true, false, false, by decide⟩

theorem r3_conclusion_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh)) && (!((va || vb) || vc))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r3_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh)) && (((vx && vy) && vz) && (((!va) && (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r3_probe2_excluded (va vb vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh)) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vz vf vh; decide +kernel)

-- Round 4. Test the goal a ∧ b.

theorem r4_premises_witness : ∃ va vb vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh)) = true := by
  exact ⟨true, true, true, true, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh)) && (!(va && vb))) = true := by
  exact ⟨false, true, true, true, true, true, false, by decide⟩

theorem r4_original_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh)) && (!((va || vb) || vc))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r4_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh)) && (((vx && vy) && vz) && (((!va) && (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r4_probe2_excluded (va vb vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh)) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vz vf vh; decide +kernel)

-- Round 5. Set the direction premise to b → c.

theorem r5_premises_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh) && ((!vb) || vc)) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh) && ((!vb) || vc)) && (!(va && vb))) = true := by
  exact ⟨false, true, true, true, true, true, true, false, by decide⟩

theorem r5_original_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh) && ((!vb) || vc)) && (!((va || vb) || vc))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r5_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh) && ((!vb) || vc)) && (((vx && vy) && vz) && (((!va) &&
      (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r5_probe2_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh) && ((!vb) || vc)) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

-- Round 6. Test the goal b ∧ c.

theorem r6_premises_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh) && ((!vb) || vc)) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r6_conclusion_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh) && ((!vb) || vc)) && (!(vb && vc))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r6_original_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh) && ((!vb) || vc)) && (!((va || vb) || vc))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r6_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh) && ((!vb) || vc)) && (((vx && vy) && vz) && (((!va) &&
      (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r6_probe2_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && (!vh) && ((!vb) || vc)) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

-- Round 7. Remove the separate premise.

theorem r7_premises_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc)) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc)) && (!(vb && vc))) = true := by
  exact ⟨false, false, false, true, true, true, true, true, by decide⟩

theorem r7_original_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc)) && (!((va || vb) || vc))) = true := by
  exact ⟨false, false, false, true, true, true, true, true, by decide⟩

theorem r7_probe1_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc)) && (((vx && vy) && vz) && (((!va) && (!vb)) &&
      (!vc)))) = true := by
  exact ⟨false, false, false, true, true, true, true, true, by decide⟩

theorem r7_probe2_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc)) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

-- Round 8. Set the calibration premise to ¬f.

theorem r8_premises_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc) && (!vf)) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r8_conclusion_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc) && (!vf)) && (!(vb && vc))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r8_original_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc) && (!vf)) && (!((va || vb) || vc))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r8_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc) && (!vf)) && (((vx && vy) && vz) && (((!va) &&
      (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r8_probe2_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc) && (!vf)) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

-- Round 9. Test the goal a ∧ b.

theorem r9_premises_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc) && (!vf)) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r9_conclusion_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc) && (!vf)) && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r9_original_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc) && (!vf)) && (!((va || vb) || vc))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r9_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc) && (!vf)) && (((vx && vy) && vz) && (((!va) &&
      (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r9_probe2_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && (vx
      && vy) && vz && ((!vb) || vc) && (!vf)) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

-- Round 10. Remove the report premise.

theorem r10_premises_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && vz &&
      ((!vb) || vc) && (!vf)) = true := by
  exact ⟨false, true, true, false, true, true, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && vz
      && ((!vb) || vc) && (!vf)) && (!(va && vb))) = true := by
  exact ⟨false, true, true, false, true, true, false, false, by decide⟩

theorem r10_original_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && vz
      && ((!vb) || vc) && (!vf)) && (!((va || vb) || vc))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r10_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && vz
      && ((!vb) || vc) && (!vf)) && (((vx && vy) && vz) && (((!va) && (!vb)) &&
      (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r10_probe2_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) && vz
      && ((!vb) || vc) && (!vf)) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

-- Round 11. Remove the crosscheck premise.

theorem r11_premises_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf)) && (!(va && vb))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r11_original_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf)) && (!((va || vb) || vc))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r11_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf)) && (((vx && vy) && vz) && (((!va) && (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r11_probe2_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf)) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

-- Round 12. Set the report premise to ¬x ∧ ¬y.

theorem r12_premises_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy))) && (!(va && vb))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r12_original_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy))) && (!((va || vb) || vc))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r12_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy))) && (((vx && vy) && vz) && (((!va) &&
      (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r12_probe2_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy))) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

-- Round 13. Test the goal (¬a ∧ ¬b) ∧ ¬c.

theorem r13_premises_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r13_conclusion_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy))) && (!(((!va) && (!vb)) && (!vc)))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r13_original_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy))) && (!((va || vb) || vc))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r13_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy))) && (((vx && vy) && vz) && (((!va) &&
      (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r13_probe2_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy))) && ((vz && (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

-- Round 14. Set the onset premise to c → (a ∨ b).

theorem r14_premises_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    (((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy)) && ((!vc) || (va || vb))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r14_conclusion_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy)) && ((!vc) || (va || vb))) &&
      (!(((!va) && (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r14_original_witness : ∃ va vb vc vx vy vz vf vh : Bool,
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy)) && ((!vc) || (va || vb))) && (!((va
      || vb) || vc))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r14_probe1_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy)) && ((!vc) || (va || vb))) && (((vx &&
      vy) && vz) && (((!va) && (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

theorem r14_probe2_excluded (va vb vc vx vy vz vf vh : Bool) :
    ((((vx == (va || vf)) && (vy == (vb || vf))) && (vz == (vb || (vh && vf))) &&
      ((!vb) || vc) && (!vf) && ((!vx) && (!vy)) && ((!vc) || (va || vb))) && ((vz &&
      (!vh)) && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vf vh; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb vc : Bool,
    (((va || vb) || vc)) = true := by
  exact ⟨true, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vx vy vz : Bool,
    ((((vx && vy) && vz) && (((!va) && (!vb)) && (!vc)))) = true := by
  exact ⟨false, false, false, true, true, true, by decide⟩

theorem p2_possible : ∃ vb vz vh : Bool,
    ((!((vz && (!vh)) && (!vb)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vc vx vy vz : Bool) :
    (((va || vb) || vc) && (((vx && vy) && vz) && (((!va) && (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz; decide +kernel)

theorem g_p2_possible : ∃ va vb vc vz vh : Bool,
    (((va || vb) || vc) && (!((vz && (!vh)) && (!vb)))) = true := by
  exact ⟨true, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vx vy vz vh : Bool,
    ((!((vz && (!vh)) && (!vb))) && (((vx && vy) && vz) && (((!va) && (!vb)) &&
      (!vc)))) = true := by
  exact ⟨false, false, false, true, true, true, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vc vx vy vz vh : Bool) :
    (((va || vb) || vc) && (!((vz && (!vh)) && (!vb))) && (((vx && vy) && vz) &&
      (((!va) && (!vb)) && (!vc)))) = false := by
  first
  | grind
  | (revert va vb vc vx vy vz vh; decide +kernel)

end Philosophy.Tests.Boolean.Falsifiability
