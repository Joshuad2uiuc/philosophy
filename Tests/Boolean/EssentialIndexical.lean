module

import Init

/-!
# Perry · The essential indexical

Can a self-locating cue justify inspection at the tie?

Each of two worlds has six successful and six failed units. A cue removes blocks of three and
one failed units in each. Success costs 1, failure 7, following 3. Failure always remains. Prior
mean inspection cost is 4.

## Boolean variables

* `va` — remove three in first world
* `vb` — remove one in first
* `vc` — remove three in second
* `vd` — remove one in second
* `vt` — break mean ties toward inspection
* `vi` — inspect
* `vw` — use worst loss instead of mean

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* policy — `i ↔ (¬w ∧ ((a ∧ c) ∧ ((b ∨ d) ∨ t)))`
* first — `a`
* mean — `¬w`

Initial goal G — `i`

* P1 (allow) — `((a ∧ c) ∧ (¬b ∧ ¬d)) ∧ ((¬w ∧ t) ∧ i)`
* P2 (forbid) — `((a ∧ c) ∧ (¬b ∧ ¬d)) ∧ ((¬w ∧ ¬t) ∧ i)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.EssentialIndexical

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw)) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw)) && (!vi)) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw)) && (((va
      && vc) && ((!vb) && (!vd))) && (((!vw) && vt) && vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r0_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw)) && (((va
      && vc) && ((!vb) && (!vd))) && (((!vw) && (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 1. Set the balance premise to a ↔ c.

theorem r1_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && (va ==
      vc)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && (va ==
      vc)) && (!vi)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && (va ==
      vc)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && vt) && vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r1_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && (va ==
      vc)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 2. Set the balance premise to (a ↔ c) ∧ (b ↔ d).

theorem r2_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd))) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd))) && (!vi)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd))) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && vt) &&
      vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r2_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd))) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && (!vt)) &&
      vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 3. Set the tie premise to ¬b.

theorem r3_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb)) && (!vi)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) &&
      vt) && vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r3_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) &&
      (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 4. Test the goal i ↔ t.

theorem r4_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb)) && (!(vi == vt))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r4_original_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb)) && (!vi)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r4_probe1_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) &&
      vt) && vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r4_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) &&
      (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 5. Set the inertia premise to ¬t.

theorem r5_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb) && (!vt)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r5_conclusion_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb) && (!vt)) && (!(vi == vt))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r5_original_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb) && (!vt)) && (!vi)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r5_probe1_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb) && (!vt)) && (((va && vc) && ((!vb) && (!vd))) &&
      (((!vw) && vt) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r5_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb) && (!vt)) && (((va && vc) && ((!vb) && (!vd))) &&
      (((!vw) && (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 6. Test the goal i.

theorem r6_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb) && (!vt)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb) && (!vt)) && (!vi)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r6_probe1_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb) && (!vt)) && (((va && vc) && ((!vb) && (!vd))) &&
      (((!vw) && vt) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r6_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vb) && (!vt)) && (((va && vc) && ((!vb) && (!vd))) &&
      (((!vw) && (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 7. Set the tie premise to b.

theorem r7_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && vb && (!vt)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r7_conclusion_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && vb && (!vt)) && (!vi)) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r7_probe1_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && vb && (!vt)) && (((va && vc) && ((!vb) && (!vd))) &&
      (((!vw) && vt) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && vb && (!vt)) && (((va && vc) && ((!vb) && (!vd))) &&
      (((!vw) && (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 8. Remove the mean premise.

theorem r8_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && ((va == vc) && (vb
      == vd)) && vb && (!vt)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && ((va == vc) &&
      (vb == vd)) && vb && (!vt)) && (!vi)) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r8_probe1_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && ((va == vc) &&
      (vb == vd)) && vb && (!vt)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) &&
      vt) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && ((va == vc) &&
      (vb == vd)) && vb && (!vt)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) &&
      (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 9. Test the goal i ↔ ¬w.

theorem r9_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && ((va == vc) && (vb
      == vd)) && vb && (!vt)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r9_conclusion_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && ((va == vc) &&
      (vb == vd)) && vb && (!vt)) && (!(vi == (!vw)))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r9_original_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && ((va == vc) &&
      (vb == vd)) && vb && (!vt)) && (!vi)) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r9_probe1_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && ((va == vc) &&
      (vb == vd)) && vb && (!vt)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) &&
      vt) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && ((va == vc) &&
      (vb == vd)) && vb && (!vt)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) &&
      (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 10. Set the balance premise to a ↔ c.

theorem r10_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (va == vc) && vb
      && (!vt)) = true := by
  exact ⟨true, true, true, false, false, true, false, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (va == vc) && vb
      && (!vt)) && (!(vi == (!vw)))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r10_original_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (va == vc) && vb
      && (!vt)) && (!vi)) = true := by
  exact ⟨true, true, true, false, false, false, true, by decide⟩

theorem r10_probe1_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (va == vc) && vb
      && (!vt)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && vt) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (va == vc) && vb
      && (!vt)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Round 11. Remove the first premise.

theorem r11_premises_witness : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && (va == vc) && vb &&
      (!vt)) = true := by
  exact ⟨false, true, false, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && (va == vc) && vb &&
      (!vt)) && (!(vi == (!vw)))) = true := by
  exact ⟨false, true, false, false, false, false, false, by decide⟩

theorem r11_original_witness : ∃ va vb vc vd vt vi vw : Bool,
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && (va == vc) && vb &&
      (!vt)) && (!vi)) = true := by
  exact ⟨false, true, false, false, false, false, false, by decide⟩

theorem r11_probe1_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && (va == vc) && vb &&
      (!vt)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && vt) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd vt vi vw : Bool) :
    (((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && (va == vc) && vb &&
      (!vt)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vi : Bool,
    (vi) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd vt vi vw : Bool,
    ((((va && vc) && ((!vb) && (!vd))) && (((!vw) && vt) && vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem p2_possible : ∃ va vb vc vd vt vi vw : Bool,
    ((!(((va && vc) && ((!vb) && (!vd))) && (((!vw) && (!vt)) && vi)))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vd vt vi vw : Bool,
    (vi && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && vt) && vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem g_p2_possible : ∃ va vb vc vd vt vi vw : Bool,
    (vi && (!(((va && vc) && ((!vb) && (!vd))) && (((!vw) && (!vt)) && vi)))) = true := by
  exact ⟨false, false, false, false, false, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd vt vi vw : Bool,
    ((!(((va && vc) && ((!vb) && (!vd))) && (((!vw) && (!vt)) && vi))) && (((va && vc)
      && ((!vb) && (!vd))) && (((!vw) && vt) && vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vd vt vi vw : Bool,
    (vi && (!(((va && vc) && ((!vb) && (!vd))) && (((!vw) && (!vt)) && vi))) && (((va
      && vc) && ((!vb) && (!vd))) && (((!vw) && vt) && vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

-- Combined premises using round 2 as the reference. Test G and the raw probe patterns.
-- policy — i ↔ (¬w ∧ ((a ∧ c) ∧ ((b ∨ d) ∨ t)))
-- first — a
-- mean — ¬w
-- balance — (a ↔ c) ∧ (b ↔ d)
-- tieBreak — t

theorem combined_possible : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && vt) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem combined_failure_impossible (va vb vc vd vt vi vw : Bool) :
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && vt && (!vi)) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

theorem combined_p1_possible : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && vt && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && vt)
      && vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem combined_p2_impossible (va vb vc vd vt vi vw : Bool) :
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && vt && (((va && vc) && ((!vb) && (!vd))) && (((!vw) &&
      (!vt)) && vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

-- Reversion 1. Remove tieBreak. Keep the other combined premises.

theorem revert1_possible : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd))) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem revert1_failure_possible : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (!vi)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem revert1_p1_possible : ∃ va vb vc vd vt vi vw : Bool,
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && vt) &&
      vi))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem revert1_p2_impossible (va vb vc vd vt vi vw : Bool) :
    ((vi == ((!vw) && ((va && vc) && ((vb || vd) || vt)))) && va && (!vw) && ((va ==
      vc) && (vb == vd)) && (((va && vc) && ((!vb) && (!vd))) && (((!vw) && (!vt)) &&
      vi))) = false := by
  first
  | grind
  | (revert va vb vc vd vt vi vw; decide +kernel)

end Philosophy.Tests.Boolean.EssentialIndexical
