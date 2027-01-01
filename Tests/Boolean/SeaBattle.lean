module

import Init

/-!
# Aristotle · Tomorrow’s sea battle

Which forecasts can a sample of voyages settle?

Sailing without wind is actual and always sampled. The three other profiles may be live and
sampled. A sample is adequate for a question when any live disagreement with actuality occurs in
the sample. This tests past fixation without choosing a theory of present truth.

## Boolean variables

* `vb` — wind only live
* `vc` — sailing with wind live
* `vd` — neither live
* `vx` — wind only sampled
* `vy` — sailing with wind sampled
* `vz` — neither sampled

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* live — `((x → b) ∧ ((y → c) ∧ (z → d)))`
* sample — `(x ∧ (¬y ∧ ¬z))`

Initial goal G — `(((b ∨ d) → (x ∨ z)) ∧ ((b ∨ c) → (x ∨ y)))`

* P1 (allow) — `b ∧ ¬c ∧ d ∧ x ∧ ¬y ∧ ¬z`
* P2 (forbid) — `(x ∧ ¬b) ∨ (y ∧ ¬c) ∨ (z ∧ ¬d)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.SeaBattle

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && ((!vy) && (!vz)))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r0_conclusion_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && ((!vy) && (!vz))))
      && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx || vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r0_probe1_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && ((!vy) && (!vz))))
      && (((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem r0_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && ((!vy) && (!vz))))
      && (((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 1. Test the goal (c → y).

theorem r1_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && ((!vy) && (!vz)))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && ((!vy) && (!vz))))
      && (!((!vc) || vy))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

theorem r1_original_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && ((!vy) && (!vz))))
      && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx || vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r1_probe1_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && ((!vy) && (!vz))))
      && (((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem r1_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && ((!vy) && (!vz))))
      && (((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 2. Set the sample premise to (x ∧ ¬z).

theorem r2_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz))) &&
      (!((!vc) || vy))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

theorem r2_original_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz))) &&
      (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx || vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r2_probe1_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz))) && (((((vb
      && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem r2_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz))) && (((vx
      && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 3. Set the joint premise to (c → (x ↔ y)).

theorem r3_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc) ||
      (vx == vy))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r3_conclusion_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (!((!vc) || vy))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r3_original_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx ||
      vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r3_probe1_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem r3_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 4. Test the goal ((((b ∨ d) → (x ∨ z)) ∧ ((b ∨ c) → (x ∨ y))) ∧ (c → y)).

theorem r4_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc) ||
      (vx == vy))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r4_conclusion_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (!((((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx ||
      vy))) && ((!vc) || vy)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r4_original_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx ||
      vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r4_probe1_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem r4_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 5. Test the goal (d → z).

theorem r5_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc) ||
      (vx == vy))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (!((!vd) || vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem r5_original_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx ||
      vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r5_probe1_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem r5_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && ((!vc)
      || (vx == vy))) && (((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 6. Set the joint premise to ((c → (x ↔ y)) ∧ (d → y)).

theorem r6_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && (((!vc)
      || (vx == vy)) && ((!vd) || vy))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && (((!vc)
      || (vx == vy)) && ((!vd) || vy))) && (!((!vd) || vz))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r6_original_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && (((!vc)
      || (vx == vy)) && ((!vd) || vy))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb
      || vc)) || (vx || vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r6_probe1_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && (((!vc)
      || (vx == vy)) && ((!vd) || vy))) && (((((vb && (!vc)) && vd) && vx) && (!vy))
      && (!vz))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r6_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (vx && (!vz)) && (((!vc)
      || (vx == vy)) && ((!vd) || vy))) && (((vx && (!vb)) || (vy && (!vc))) || (vz &&
      (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 7. Set the sample premise to x.

theorem r7_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || vy))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || vy))) && (!((!vd) || vz))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r7_original_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || vy))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) ||
      (vx || vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r7_probe1_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || vy))) && (((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r7_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || vy))) && (((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 8. Set the joint premise to ((c → (x ↔ y)) ∧ (d → (x ↔ z))).

theorem r8_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || (vx == vz)))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r8_conclusion_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || (vx == vz)))) && (!((!vd) || vz))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r8_original_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || (vx == vz)))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb ||
      vc)) || (vx || vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r8_probe1_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || (vx == vz)))) && (((((vb && (!vc)) && vd) && vx) && (!vy)) &&
      (!vz))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r8_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || (vx == vz)))) && (((vx && (!vb)) || (vy && (!vc))) || (vz &&
      (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 9. Test the goal ((b → x) ∧ ((c → y) ∧ (d → z))).

theorem r9_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || (vx == vz)))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem r9_conclusion_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || (vx == vz)))) && (!(((!vb) || vx) && (((!vc) || vy) && ((!vd)
      || vz))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r9_original_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || (vx == vz)))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb ||
      vc)) || (vx || vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r9_probe1_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || (vx == vz)))) && (((((vb && (!vc)) && vd) && vx) && (!vy)) &&
      (!vz))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r9_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && vx && (((!vc) || (vx ==
      vy)) && ((!vd) || (vx == vz)))) && (((vx && (!vb)) || (vy && (!vc))) || (vz &&
      (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 10. Remove the sample premise.

theorem r10_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || (vx == vy)) &&
      ((!vd) || (vx == vz)))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || (vx == vy)) &&
      ((!vd) || (vx == vz)))) && (!(((!vb) || vx) && (((!vc) || vy) && ((!vd) ||
      vz))))) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r10_original_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || (vx == vy)) &&
      ((!vd) || (vx == vz)))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) ||
      (vx || vy))))) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r10_probe1_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || (vx == vy)) &&
      ((!vd) || (vx == vz)))) && (((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r10_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || (vx == vy)) &&
      ((!vd) || (vx == vz)))) && (((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 11. Set the joint premise to ((c → y) ∧ (d → z)).

theorem r11_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz))) && (!(((!vb) || vx) && (((!vc) || vy) && ((!vd) || vz))))) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r11_original_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx || vy))))) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r11_probe1_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz))) && (((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r11_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz))) && (((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 12. Test the goal ((((b ∨ d) → (x ∨ z)) ∧ ((b ∨ c) → (x ∨ y))) ∧ (c → y)).

theorem r12_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz))) && (!((((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx || vy)))
      && ((!vc) || vy)))) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r12_original_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx || vy))))) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r12_probe1_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz))) && (((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r12_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz))) && (((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 13. Set the wind premise to (b → (x ∨ y)).

theorem r13_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz)) && ((!vb) || (vx || vy))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r13_conclusion_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz)) && ((!vb) || (vx || vy))) && (!((((!(vb || vd)) || (vx || vz)) && ((!(vb
      || vc)) || (vx || vy))) && ((!vc) || vy)))) = true := by
  exact ⟨true, true, false, false, true, false, by decide⟩

theorem r13_original_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz)) && ((!vb) || (vx || vy))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb
      || vc)) || (vx || vy))))) = true := by
  exact ⟨true, true, false, false, true, false, by decide⟩

theorem r13_probe1_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz)) && ((!vb) || (vx || vy))) && (((((vb && (!vc)) && vd) && vx) && (!vy))
      && (!vz))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r13_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && (((!vc) || vy) && ((!vd)
      || vz)) && ((!vb) || (vx || vy))) && (((vx && (!vb)) || (vy && (!vc))) || (vz &&
      (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 14. Set the joint premise to (c → y).

theorem r14_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && ((!vc) || vy) && ((!vb) ||
      (vx || vy))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r14_conclusion_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && ((!vc) || vy) && ((!vb)
      || (vx || vy))) && (!((((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx ||
      vy))) && ((!vc) || vy)))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem r14_original_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && ((!vc) || vy) && ((!vb)
      || (vx || vy))) && (!(((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx ||
      vy))))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem r14_probe1_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && ((!vc) || vy) && ((!vb)
      || (vx || vy))) && (((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem r14_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && ((!vc) || vy) && ((!vb)
      || (vx || vy))) && (((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Round 15. Set the sailing premise to ((b ∨ d) → (x ∨ z)).

theorem r15_premises_witness : ∃ vb vc vd vx vy vz : Bool,
    ((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && ((!vc) || vy) && ((!vb) ||
      (vx || vy)) && ((!(vb || vd)) || (vx || vz))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r15_conclusion_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && ((!vc) || vy) && ((!vb)
      || (vx || vy)) && ((!(vb || vd)) || (vx || vz))) && (!((((!(vb || vd)) || (vx ||
      vz)) && ((!(vb || vc)) || (vx || vy))) && ((!vc) || vy)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r15_original_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && ((!vc) || vy) && ((!vb)
      || (vx || vy)) && ((!(vb || vd)) || (vx || vz))) && (!(((!(vb || vd)) || (vx ||
      vz)) && ((!(vb || vc)) || (vx || vy))))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

theorem r15_probe1_witness : ∃ vb vc vd vx vy vz : Bool,
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && ((!vc) || vy) && ((!vb)
      || (vx || vy)) && ((!(vb || vd)) || (vx || vz))) && (((((vb && (!vc)) && vd) &&
      vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem r15_probe2_excluded (vb vc vd vx vy vz : Bool) :
    (((((!vx) || vb) && (((!vy) || vc) && ((!vz) || vd))) && ((!vc) || vy) && ((!vb)
      || (vx || vy)) && ((!(vb || vd)) || (vx || vz))) && (((vx && (!vb)) || (vy &&
      (!vc))) || (vz && (!vd)))) = false := by
  first
  | grind
  | (revert vb vc vd vx vy vz; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vb vc vd vx vy vz : Bool,
    ((((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx || vy)))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vb vc vd vx vy vz : Bool,
    ((((((vb && (!vc)) && vd) && vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem p2_possible : ∃ vb vc vd vx vy vz : Bool,
    ((!(((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd))))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vb vc vd vx vy vz : Bool,
    ((((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx || vy))) && (((((vb &&
      (!vc)) && vd) && vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem g_p2_possible : ∃ vb vc vd vx vy vz : Bool,
    ((((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx || vy))) && (!(((vx &&
      (!vb)) || (vy && (!vc))) || (vz && (!vd))))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vb vc vd vx vy vz : Bool,
    ((!(((vx && (!vb)) || (vy && (!vc))) || (vz && (!vd)))) && (((((vb && (!vc)) &&
      vd) && vx) && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vb vc vd vx vy vz : Bool,
    ((((!(vb || vd)) || (vx || vz)) && ((!(vb || vc)) || (vx || vy))) && (!(((vx &&
      (!vb)) || (vy && (!vc))) || (vz && (!vd)))) && (((((vb && (!vc)) && vd) && vx)
      && (!vy)) && (!vz))) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

end Philosophy.Tests.Boolean.SeaBattle
