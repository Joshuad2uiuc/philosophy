module

import Init

/-!
# Williams · Integrity and negative responsibility

When does Jim have grounds to expect a rescue?

One prisoner is selectable. Refusal costs zero or twenty lives and shooting costs one or twenty.
Forecasts are evidence judgments, without numerical odds.

## Boolean variables

* `vt` — Pedro would kill all on refusal
* `vp` — Pedro would spare nineteen after the shot
* `vx` — Jim has good grounds to expect the threat carried out
* `vy` — Jim has good grounds to expect the promise kept
* `vs` — shooting would save lives on balance
* `vw` — Jim has a prospective rescue reason to shoot
* `vc` — a commitment against killing bears on Jim
* `vr` — Jim has decisive reason to shoot

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* threat — `t`
* promise — `p`
* count — `s ↔ (t ∧ p)`
* forecast — `w ↔ (x ∧ y)`
* choice — `r ↔ w`

Initial goal G — `s`

* P1 (allow) — `s ∧ ¬w`
* P2 (forbid) — `s ∧ (¬t ∨ ¬p)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Integrity

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vt vp vx vy vs vw vr : Bool,
    (vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw)) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r0_conclusion_excluded (vt vp vx vy vs vw vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw)) && (!vs)) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vr; decide +kernel)

theorem r0_probe1_witness : ∃ vt vp vx vy vs vw vr : Bool,
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw)) && (vs &&
      (!vw))) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r0_probe2_excluded (vt vp vx vy vs vw vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw)) && (vs &&
      ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vr; decide +kernel)

-- Round 1. Test the goal w.

theorem r1_premises_witness : ∃ vt vp vx vy vs vw vr : Bool,
    (vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw)) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vt vp vx vy vs vw vr : Bool,
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw)) && (!vw)) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r1_original_excluded (vt vp vx vy vs vw vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw)) && (!vs)) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vr; decide +kernel)

theorem r1_probe1_witness : ∃ vt vp vx vy vs vw vr : Bool,
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw)) && (vs &&
      (!vw))) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r1_probe2_excluded (vt vp vx vy vs vw vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw)) && (vs &&
      ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vr; decide +kernel)

-- Round 2. Set the trust premise to p → y.

theorem r2_premises_witness : ∃ vt vp vx vy vs vw vr : Bool,
    (vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw) && ((!vp) ||
      vy)) = true := by
  exact ⟨true, true, false, true, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vt vp vx vy vs vw vr : Bool,
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw) && ((!vp) ||
      vy)) && (!vw)) = true := by
  exact ⟨true, true, false, true, true, false, false, by decide⟩

theorem r2_original_excluded (vt vp vx vy vs vw vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw) && ((!vp) ||
      vy)) && (!vs)) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vr; decide +kernel)

theorem r2_probe1_witness : ∃ vt vp vx vy vs vw vr : Bool,
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw) && ((!vp) ||
      vy)) && (vs && (!vw))) = true := by
  exact ⟨true, true, false, true, true, false, false, by decide⟩

theorem r2_probe2_excluded (vt vp vx vy vs vw vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw) && ((!vp) ||
      vy)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vr; decide +kernel)

-- Round 3. Set the fear premise to t → x.

theorem r3_premises_witness : ∃ vt vp vx vy vs vw vr : Bool,
    (vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw) && ((!vp) ||
      vy) && ((!vt) || vx)) = true := by
  exact ⟨true, true, true, true, true, true, true, by decide⟩

theorem r3_conclusion_excluded (vt vp vx vy vs vw vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw) && ((!vp) ||
      vy) && ((!vt) || vx)) && (!vw)) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vr; decide +kernel)

theorem r3_original_excluded (vt vp vx vy vs vw vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw) && ((!vp) ||
      vy) && ((!vt) || vx)) && (!vs)) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vr; decide +kernel)

theorem r3_probe1_excluded (vt vp vx vy vs vw vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw) && ((!vp) ||
      vy) && ((!vt) || vx)) && (vs && (!vw))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vr; decide +kernel)

theorem r3_probe2_excluded (vt vp vx vy vs vw vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == vw) && ((!vp) ||
      vy) && ((!vt) || vx)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vr; decide +kernel)

-- Round 4. Set the choice premise to r ↔ (w ∧ ¬c).

theorem r4_premises_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) = true := by
  exact ⟨true, true, true, true, true, true, true, false, by decide⟩

theorem r4_conclusion_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (!vw)) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r4_original_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (!vs)) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r4_probe1_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (vs && (!vw))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r4_probe2_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

-- Round 5. Test the goal r.

theorem r5_premises_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) = true := by
  exact ⟨true, true, true, true, true, true, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (!vr)) = true := by
  exact ⟨true, true, true, true, true, true, true, false, by decide⟩

theorem r5_original_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (!vs)) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r5_probe1_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (vs && (!vw))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r5_probe2_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

-- Round 6. Test the goal (w ∧ ¬r) → c.

theorem r6_premises_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) = true := by
  exact ⟨true, true, true, true, true, true, true, false, by decide⟩

theorem r6_conclusion_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (!((!(vw && (!vr))) || vc))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r6_original_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (!vs)) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r6_probe1_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (vs && (!vw))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r6_probe2_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && vp && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

-- Round 7. Remove the promise premise.

theorem r7_premises_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vp)
      || vy) && ((!vt) || vx)) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r7_conclusion_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (!((!(vw && (!vr))) || vc))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r7_original_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (!vs)) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r7_probe1_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (vs && (!vw))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r7_probe2_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

-- Round 8. Test the goal r → s.

theorem r8_premises_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vp)
      || vy) && ((!vt) || vx)) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (!((!vr) || vs))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r8_original_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (!vs)) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r8_probe1_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (vs && (!vw))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r8_probe2_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) &&
      ((!vp) || vy) && ((!vt) || vx)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

-- Round 9. Set the trust premise to p ↔ y.

theorem r9_premises_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp ==
      vy) && ((!vt) || vx)) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp
      == vy) && ((!vt) || vx)) && (!((!vr) || vs))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r9_original_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp
      == vy) && ((!vt) || vx)) && (!vs)) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r9_probe1_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp
      == vy) && ((!vt) || vx)) && (vs && (!vw))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r9_probe2_excluded (vt vp vx vy vs vw vc vr : Bool) :
    ((vt && (vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp
      == vy) && ((!vt) || vx)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

-- Round 10. Remove the threat premise.

theorem r10_premises_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    ((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp == vy)
      && ((!vt) || vx)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp == vy)
      && ((!vt) || vx)) && (!((!vr) || vs))) = true := by
  exact ⟨false, true, true, true, false, true, false, true, by decide⟩

theorem r10_original_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp == vy)
      && ((!vt) || vx)) && (!vs)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r10_probe1_excluded (vt vp vx vy vs vw vc vr : Bool) :
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp == vy)
      && ((!vt) || vx)) && (vs && (!vw))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r10_probe2_excluded (vt vp vx vy vs vw vc vr : Bool) :
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp == vy)
      && ((!vt) || vx)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

-- Round 11. Set the fear premise to x → t.

theorem r11_premises_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    ((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp == vy)
      && ((!vx) || vt)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r11_conclusion_excluded (vt vp vx vy vs vw vc vr : Bool) :
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp == vy)
      && ((!vx) || vt)) && (!((!vr) || vs))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r11_original_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp == vy)
      && ((!vx) || vt)) && (!vs)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r11_probe1_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp == vy)
      && ((!vx) || vt)) && (vs && (!vw))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r11_probe2_excluded (vt vp vx vy vs vw vc vr : Bool) :
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && (vp == vy)
      && ((!vx) || vt)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

-- Round 12. Set the trust premise to y → p.

theorem r12_premises_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    ((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vy) ||
      vp) && ((!vx) || vt)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r12_conclusion_excluded (vt vp vx vy vs vw vc vr : Bool) :
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vy) ||
      vp) && ((!vx) || vt)) && (!((!vr) || vs))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

theorem r12_original_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vy) ||
      vp) && ((!vx) || vt)) && (!vs)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r12_probe1_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vy) ||
      vp) && ((!vx) || vt)) && (vs && (!vw))) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r12_probe2_excluded (vt vp vx vy vs vw vc vr : Bool) :
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vy) ||
      vp) && ((!vx) || vt)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

-- Round 13. Test the goal s → w.

theorem r13_premises_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    ((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vy) ||
      vp) && ((!vx) || vt)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r13_conclusion_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vy) ||
      vp) && ((!vx) || vt)) && (!((!vs) || vw))) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r13_original_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vy) ||
      vp) && ((!vx) || vt)) && (!vs)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r13_probe1_witness : ∃ vt vp vx vy vs vw vc vr : Bool,
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vy) ||
      vp) && ((!vx) || vt)) && (vs && (!vw))) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r13_probe2_excluded (vt vp vx vy vs vw vc vr : Bool) :
    (((vs == (vt && vp)) && (vw == (vx && vy)) && (vr == (vw && (!vc))) && ((!vy) ||
      vp) && ((!vx) || vt)) && (vs && ((!vt) || (!vp)))) = false := by
  first
  | grind
  | (revert vt vp vx vy vs vw vc vr; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vs : Bool,
    (vs) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vs vw : Bool,
    ((vs && (!vw))) = true := by
  exact ⟨true, false, by decide⟩

theorem p2_possible : ∃ vt vp vs : Bool,
    ((!(vs && ((!vt) || (!vp))))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vs vw : Bool,
    (vs && (vs && (!vw))) = true := by
  exact ⟨true, false, by decide⟩

theorem g_p2_possible : ∃ vt vp vs : Bool,
    (vs && (!(vs && ((!vt) || (!vp))))) = true := by
  exact ⟨true, true, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vt vp vs vw : Bool,
    ((!(vs && ((!vt) || (!vp)))) && (vs && (!vw))) = true := by
  exact ⟨true, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vt vp vs vw : Bool,
    (vs && (!(vs && ((!vt) || (!vp)))) && (vs && (!vw))) = true := by
  exact ⟨true, true, true, false, by decide⟩

end Philosophy.Tests.Boolean.Integrity
