module

import Init

/-!
# Aristotle · The function argument

Does excusable inactivity preserve a place among the best lives?

Both outer phases are excellent. Compare a middle phase with the corresponding phase of an
available perfect life. The only ranking question is whether that rival wins. Nonexercise when
able is deliberate unless excused.

## Boolean variables

* `vo` — opportunity available
* `vx` — exercise occurs
* `ve` — excellent performance
* `vr` — refusal has independent excuse
* `vb` — blameworthy specifically for refusal
* `vd` — perfect rival defeats this life
* `vg` — grave external loss

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* possible — `x → o`
* excellent — `e → x`
* fault — `b ↔ ((o ∧ ¬x) ∧ ¬r)`
* strict — `d ↔ ¬e`
* gap — `¬x`

Initial goal G — `¬b → ¬d`

* P1 (allow) — `(¬o ∧ g) ∧ (¬b ∧ d)`
* P2 (forbid) — `(o ∧ ¬x) ∧ (¬r ∧ ¬b)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.FunctionArgument

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vo vx ve vr vb vd : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      (!ve)) && (!vx)) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r0_conclusion_witness : ∃ vo vx ve vr vb vd : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      (!ve)) && (!vx)) && (!((!(!vb)) || (!vd)))) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r0_probe1_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      (!ve)) && (!vx)) && (((!vo) && vg) && ((!vb) && vd))) = true := by
  exact ⟨false, false, false, false, false, true, true, by decide⟩

theorem r0_probe2_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      (!ve)) && (!vx)) && ((vo && (!vx)) && ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

-- Round 1. Set the capacity premise to ¬o.

theorem r1_premises_witness : ∃ vo vx ve vr vb vd : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      (!ve)) && (!vx) && (!vo)) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r1_conclusion_witness : ∃ vo vx ve vr vb vd : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      (!ve)) && (!vx) && (!vo)) && (!((!(!vb)) || (!vd)))) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r1_probe1_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      (!ve)) && (!vx) && (!vo)) && (((!vo) && vg) && ((!vb) && vd))) = true := by
  exact ⟨false, false, false, false, false, true, true, by decide⟩

theorem r1_probe2_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      (!ve)) && (!vx) && (!vo)) && ((vo && (!vx)) && ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

-- Round 2. Set the strict premise to d ↔ (o ∧ ¬e).

theorem r2_premises_witness : ∃ vo vx ve vr vb vd : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vo)) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r2_conclusion_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vo)) && (!((!(!vb)) || (!vd)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

theorem r2_probe1_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vo)) && (((!vo) && vg) && ((!vb) && vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r2_probe2_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vo)) && ((vo && (!vx)) && ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

-- Round 3. Set the capacity premise to o.

theorem r3_premises_witness : ∃ vo vx ve vr vb vd : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo) = true := by
  exact ⟨true, false, false, true, false, true, by decide⟩

theorem r3_conclusion_witness : ∃ vo vx ve vr vb vd : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo) && (!((!(!vb)) || (!vd)))) = true := by
  exact ⟨true, false, false, true, false, true, by decide⟩

theorem r3_probe1_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo) && (((!vo) && vg) && ((!vb) && vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r3_probe2_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo) && ((vo && (!vx)) && ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

-- Round 4. Set the excuse premise to ¬r.

theorem r4_premises_witness : ∃ vo vx ve vr vb vd : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo && (!vr)) = true := by
  exact ⟨true, false, false, false, true, true, by decide⟩

theorem r4_conclusion_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo && (!vr)) && (!((!(!vb)) || (!vd)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

theorem r4_probe1_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo && (!vr)) && (((!vo) && vg) && ((!vb) && vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r4_probe2_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo && (!vr)) && ((vo && (!vx)) && ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

-- Round 5. Test the goal b ∧ d.

theorem r5_premises_witness : ∃ vo vx ve vr vb vd : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo && (!vr)) = true := by
  exact ⟨true, false, false, false, true, true, by decide⟩

theorem r5_conclusion_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo && (!vr)) && (!(vb && vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

theorem r5_original_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo && (!vr)) && (!((!(!vb)) || (!vd)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

theorem r5_probe1_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo && (!vr)) && (((!vo) && vg) && ((!vb) && vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r5_probe2_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && vo && (!vr)) && ((vo && (!vx)) && ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

-- Round 6. Remove the capacity premise.

theorem r6_premises_witness : ∃ vo vx ve vr vb vd : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vr)) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vo vx ve vr vb vd : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vr)) && (!(vb && vd))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r6_original_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vr)) && (!((!(!vb)) || (!vd)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

theorem r6_probe1_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vr)) && (((!vo) && vg) && ((!vb) && vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r6_probe2_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vr)) && ((vo && (!vx)) && ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

-- Round 7. Test the goal b ↔ d.

theorem r7_premises_witness : ∃ vo vx ve vr vb vd : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vr)) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r7_conclusion_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vr)) && (!(vb == vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

theorem r7_original_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vr)) && (!((!(!vb)) || (!vd)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

theorem r7_probe1_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vr)) && (((!vo) && vg) && ((!vb) && vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r7_probe2_excluded (vo vx ve vr vb vd : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == (vo
      && (!ve))) && (!vx) && (!vr)) && ((vo && (!vx)) && ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd; decide +kernel)

-- Round 8. Set the strict premise to d ↔ ((o ∧ ¬e) ∨ g).

theorem r8_premises_witness : ∃ vo vx ve vr vb vd vg : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == ((vo
      && (!ve)) || vg)) && (!vx) && (!vr)) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vx) && (!vr)) && (!(vb == vd))) = true := by
  exact ⟨false, false, false, false, false, true, true, by decide⟩

theorem r8_original_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vx) && (!vr)) && (!((!(!vb)) || (!vd)))) = true := by
  exact ⟨false, false, false, false, false, true, true, by decide⟩

theorem r8_probe1_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vx) && (!vr)) && (((!vo) && vg) && ((!vb) && vd))) = true := by
  exact ⟨false, false, false, false, false, true, true, by decide⟩

theorem r8_probe2_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vx) && (!vr)) && ((vo && (!vx)) && ((!vr) &&
      (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

-- Round 9. Set the cost premise to g → o.

theorem r9_premises_witness : ∃ vo vx ve vr vb vd vg : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == ((vo
      && (!ve)) || vg)) && (!vx) && (!vr) && ((!vg) || vo)) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vx) && (!vr) && ((!vg) || vo)) && (!(vb == vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r9_original_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vx) && (!vr) && ((!vg) || vo)) && (!((!(!vb)) ||
      (!vd)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r9_probe1_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vx) && (!vr) && ((!vg) || vo)) && (((!vo) && vg) &&
      ((!vb) && vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r9_probe2_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vx) && (!vr) && ((!vg) || vo)) && ((vo && (!vx)) &&
      ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

-- Round 10. Remove the gap premise.

theorem r10_premises_witness : ∃ vo vx ve vr vb vd vg : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == ((vo
      && (!ve)) || vg)) && (!vr) && ((!vg) || vo)) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr) && ((!vg) || vo)) && (!(vb == vd))) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r10_original_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr) && ((!vg) || vo)) && (!((!(!vb)) || (!vd)))) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r10_probe1_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr) && ((!vg) || vo)) && (((!vo) && vg) && ((!vb) &&
      vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r10_probe2_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr) && ((!vg) || vo)) && ((vo && (!vx)) && ((!vr) &&
      (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

-- Round 11. Remove the cost premise.

theorem r11_premises_witness : ∃ vo vx ve vr vb vd vg : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == ((vo
      && (!ve)) || vg)) && (!vr)) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr)) && (!(vb == vd))) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r11_original_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr)) && (!((!(!vb)) || (!vd)))) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r11_probe1_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr)) && (((!vo) && vg) && ((!vb) && vd))) = true := by
  exact ⟨false, false, false, false, false, true, true, by decide⟩

theorem r11_probe2_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr)) && ((vo && (!vx)) && ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

-- Round 12. Test the goal b → d.

theorem r12_premises_witness : ∃ vo vx ve vr vb vd vg : Bool,
    (((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd == ((vo
      && (!ve)) || vg)) && (!vr)) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r12_conclusion_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr)) && (!((!vb) || vd))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

theorem r12_original_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr)) && (!((!(!vb)) || (!vd)))) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r12_probe1_witness : ∃ vo vx ve vr vb vd vg : Bool,
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr)) && (((!vo) && vg) && ((!vb) && vd))) = true := by
  exact ⟨false, false, false, false, false, true, true, by decide⟩

theorem r12_probe2_excluded (vo vx ve vr vb vd vg : Bool) :
    ((((!vx) || vo) && ((!ve) || vx) && (vb == ((vo && (!vx)) && (!vr))) && (vd ==
      ((vo && (!ve)) || vg)) && (!vr)) && ((vo && (!vx)) && ((!vr) && (!vb)))) = false := by
  first
  | grind
  | (revert vo vx ve vr vb vd vg; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vb vd : Bool,
    (((!(!vb)) || (!vd))) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vo vb vd vg : Bool,
    ((((!vo) && vg) && ((!vb) && vd))) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem p2_possible : ∃ vo vx vr vb : Bool,
    ((!((vo && (!vx)) && ((!vr) && (!vb))))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vo vb vd vg : Bool) :
    (((!(!vb)) || (!vd)) && (((!vo) && vg) && ((!vb) && vd))) = false := by
  first
  | grind
  | (revert vo vb vd vg; decide +kernel)

theorem g_p2_possible : ∃ vo vx vr vb vd : Bool,
    (((!(!vb)) || (!vd)) && (!((vo && (!vx)) && ((!vr) && (!vb))))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vo vx vr vb vd vg : Bool,
    ((!((vo && (!vx)) && ((!vr) && (!vb)))) && (((!vo) && vg) && ((!vb) && vd))) = true := by
  exact ⟨false, false, false, false, true, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vo vx vr vb vd vg : Bool) :
    (((!(!vb)) || (!vd)) && (!((vo && (!vx)) && ((!vr) && (!vb)))) && (((!vo) && vg)
      && ((!vb) && vd))) = false := by
  first
  | grind
  | (revert vo vx vr vb vd vg; decide +kernel)

end Philosophy.Tests.Boolean.FunctionArgument
