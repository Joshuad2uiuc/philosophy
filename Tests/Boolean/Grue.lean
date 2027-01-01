module

import Init

/-!
# Goodman · Grue

Does one permitted revision force a response to the first blue?

A stream is blue from the first stone. Whole-stream hypotheses are all green or all blue. Record
the empty sample, first and second observations, then a fixed tail from the third. Initial
silence costs nothing.

## Boolean variables

* `vs` — silent initially, otherwise predicts all green
* `vi` — all blue after one
* `vn` — all blue after two
* `ve` — all blue throughout the tail
* `vf` — fit to observations required at every nonempty stage

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* start — `¬s`
* budget — `(((i ↔ n) ∨ (n ↔ e)) ∧ (¬s → ((i → n) ∧ (n → e))))`
* learn — `e`
* fit — `(f → (i ∧ (n ∧ e)))`
* policy — `f`

Initial goal G — `(i ∧ n)`

* P1 (allow) — `(¬s ∧ (¬i ∧ (n ∧ e)))`
* P2 (forbid) — `(¬s ∧ (i ∧ ¬n))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Grue

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vs vi vn ve vf : Bool,
    ((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && vf) = true := by
  exact ⟨false, true, true, true, true, by decide⟩

theorem r0_conclusion_excluded (vs vi vn ve vf : Bool) :
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && vf) && (!(vi && vn))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

theorem r0_probe1_excluded (vs vi vn ve vf : Bool) :
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && vf) && ((!vs) && ((!vi) && (vn
      && ve)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

theorem r0_probe2_excluded (vs vi vn ve vf : Bool) :
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && vf) && ((!vs) && (vi &&
      (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 1. Set the policy premise to ¬f.

theorem r1_premises_witness : ∃ vs vi vn ve vf : Bool,
    ((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) = true := by
  exact ⟨false, false, false, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!(vi && vn))) = true := by
  exact ⟨false, false, false, true, false, by decide⟩

theorem r1_probe1_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && ((!vi) &&
      (vn && ve)))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r1_probe2_excluded (vs vi vn ve vf : Bool) :
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && (vi &&
      (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 2. Set the deadline premise to n.

theorem r2_premises_witness : ∃ vs vi vn ve vf : Bool,
    ((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf) && vn) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf) && vn) && (!(vi && vn))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r2_probe1_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf) && vn) && ((!vs) &&
      ((!vi) && (vn && ve)))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r2_probe2_excluded (vs vi vn ve vf : Bool) :
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf) && vn) && ((!vs) && (vi
      && (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 3. Test the goal (i ↔ n).

theorem r3_premises_witness : ∃ vs vi vn ve vf : Bool,
    ((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf) && vn) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf) && vn) && (!(vi == vn))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r3_original_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf) && vn) && (!(vi && vn))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r3_probe1_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf) && vn) && ((!vs) &&
      ((!vi) && (vn && ve)))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r3_probe2_excluded (vs vi vn ve vf : Bool) :
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf) && vn) && ((!vs) && (vi
      && (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 4. Remove the deadline premise.

theorem r4_premises_witness : ∃ vs vi vn ve vf : Bool,
    ((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) = true := by
  exact ⟨false, false, false, true, false, by decide⟩

theorem r4_conclusion_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!(vi == vn))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r4_original_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!(vi && vn))) = true := by
  exact ⟨false, false, false, true, false, by decide⟩

theorem r4_probe1_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && ((!vi) &&
      (vn && ve)))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r4_probe2_excluded (vs vi vn ve vf : Bool) :
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && (vi &&
      (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 5. Test the goal (i → n).

theorem r5_premises_witness : ∃ vs vi vn ve vf : Bool,
    ((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) = true := by
  exact ⟨false, false, false, true, false, by decide⟩

theorem r5_conclusion_excluded (vs vi vn ve vf : Bool) :
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!((!vi) || vn))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

theorem r5_original_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!(vi && vn))) = true := by
  exact ⟨false, false, false, true, false, by decide⟩

theorem r5_probe1_witness : ∃ vs vi vn ve vf : Bool,
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && ((!vi) &&
      (vn && ve)))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r5_probe2_excluded (vs vi vn ve vf : Bool) :
    (((!vs) && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && (vi &&
      (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 6. Set the start premise to s.

theorem r6_premises_witness : ∃ vs vi vn ve vf : Bool,
    (vs && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem r6_conclusion_excluded (vs vi vn ve vf : Bool) :
    ((vs && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!((!vi) || vn))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

theorem r6_original_witness : ∃ vs vi vn ve vf : Bool,
    ((vs && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!(vi && vn))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem r6_probe1_excluded (vs vi vn ve vf : Bool) :
    ((vs && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && ((!vi) &&
      (vn && ve)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

theorem r6_probe2_excluded (vs vi vn ve vf : Bool) :
    ((vs && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ve && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && (vi &&
      (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 7. Remove the learn premise.

theorem r7_premises_witness : ∃ vs vi vn ve vf : Bool,
    (vs && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ((!vf) || (vi && (vn && ve))) && (!vf)) = true := by
  exact ⟨true, false, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vs vi vn ve vf : Bool,
    ((vs && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!((!vi) || vn))) = true := by
  exact ⟨true, true, false, false, false, by decide⟩

theorem r7_original_witness : ∃ vs vi vn ve vf : Bool,
    ((vs && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!(vi && vn))) = true := by
  exact ⟨true, false, false, false, false, by decide⟩

theorem r7_probe1_excluded (vs vi vn ve vf : Bool) :
    ((vs && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && ((!vi) && (vn &&
      ve)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

theorem r7_probe2_excluded (vs vi vn ve vf : Bool) :
    ((vs && (((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) ||
      ve)))) && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && (vi && (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 8. Remove the start premise.

theorem r8_premises_witness : ∃ vs vi vn ve vf : Bool,
    ((((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) || ve)))) &&
      ((!vf) || (vi && (vn && ve))) && (!vf)) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vs vi vn ve vf : Bool,
    (((((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) || ve))))
      && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!((!vi) || vn))) = true := by
  exact ⟨true, true, false, false, false, by decide⟩

theorem r8_original_witness : ∃ vs vi vn ve vf : Bool,
    (((((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) || ve))))
      && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!(vi && vn))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r8_probe1_witness : ∃ vs vi vn ve vf : Bool,
    (((((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) || ve))))
      && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && ((!vi) && (vn && ve)))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r8_probe2_excluded (vs vi vn ve vf : Bool) :
    (((((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) || ve))))
      && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && (vi && (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 9. Test the goal ((i ∧ ¬n) → s).

theorem r9_premises_witness : ∃ vs vi vn ve vf : Bool,
    ((((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) || ve)))) &&
      ((!vf) || (vi && (vn && ve))) && (!vf)) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vs vi vn ve vf : Bool) :
    (((((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) || ve))))
      && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!((!(vi && (!vn))) || vs))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

theorem r9_original_witness : ∃ vs vi vn ve vf : Bool,
    (((((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) || ve))))
      && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!(vi && vn))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vs vi vn ve vf : Bool,
    (((((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) || ve))))
      && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && ((!vi) && (vn && ve)))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r9_probe2_excluded (vs vi vn ve vf : Bool) :
    (((((vi == vn) || (vn == ve)) && ((!(!vs)) || (((!vi) || vn) && ((!vn) || ve))))
      && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs) && (vi && (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 10. Set the budget premise to ((i ↔ n) ∨ (n ↔ e)).

theorem r10_premises_witness : ∃ vi vn ve vf : Bool,
    (((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && (!vf)) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vs vi vn ve vf : Bool,
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && (!vf)) &&
      (!((!(vi && (!vn))) || vs))) = true := by
  exact ⟨false, true, false, false, false, by decide⟩

theorem r10_original_witness : ∃ vi vn ve vf : Bool,
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && (!vf)) && (!(vi
      && vn))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vs vi vn ve vf : Bool,
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs)
      && ((!vi) && (vn && ve)))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem r10_probe2_witness : ∃ vs vi vn ve vf : Bool,
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && (!vf)) && ((!vs)
      && (vi && (!vn)))) = true := by
  exact ⟨false, true, false, false, false, by decide⟩

-- Round 11. Set the policy premise to f.

theorem r11_premises_witness : ∃ vi vn ve vf : Bool,
    (((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && vf) = true := by
  exact ⟨true, true, true, true, by decide⟩

theorem r11_conclusion_excluded (vs vi vn ve vf : Bool) :
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && vf) && (!((!(vi
      && (!vn))) || vs))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

theorem r11_original_excluded (vi vn ve vf : Bool) :
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && vf) && (!(vi &&
      vn))) = false := by
  first
  | grind
  | (revert vi vn ve vf; decide +kernel)

theorem r11_probe1_excluded (vs vi vn ve vf : Bool) :
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && vf) && ((!vs) &&
      ((!vi) && (vn && ve)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

theorem r11_probe2_excluded (vs vi vn ve vf : Bool) :
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && vf) && ((!vs) &&
      (vi && (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Round 12. Test the goal (i ∧ (n ∧ e)).

theorem r12_premises_witness : ∃ vi vn ve vf : Bool,
    (((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && vf) = true := by
  exact ⟨true, true, true, true, by decide⟩

theorem r12_conclusion_excluded (vi vn ve vf : Bool) :
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && vf) && (!(vi &&
      (vn && ve)))) = false := by
  first
  | grind
  | (revert vi vn ve vf; decide +kernel)

theorem r12_original_excluded (vi vn ve vf : Bool) :
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && vf) && (!(vi &&
      vn))) = false := by
  first
  | grind
  | (revert vi vn ve vf; decide +kernel)

theorem r12_probe1_excluded (vs vi vn ve vf : Bool) :
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && vf) && ((!vs) &&
      ((!vi) && (vn && ve)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

theorem r12_probe2_excluded (vs vi vn ve vf : Bool) :
    ((((vi == vn) || (vn == ve)) && ((!vf) || (vi && (vn && ve))) && vf) && ((!vs) &&
      (vi && (!vn)))) = false := by
  first
  | grind
  | (revert vs vi vn ve vf; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vi vn : Bool,
    ((vi && vn)) = true := by
  exact ⟨true, true, by decide⟩

theorem p1_for_p1_possible : ∃ vs vi vn ve : Bool,
    (((!vs) && ((!vi) && (vn && ve)))) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem p2_possible : ∃ vs vi vn : Bool,
    ((!((!vs) && (vi && (!vn))))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vs vi vn ve : Bool) :
    ((vi && vn) && ((!vs) && ((!vi) && (vn && ve)))) = false := by
  first
  | grind
  | (revert vs vi vn ve; decide +kernel)

theorem g_p2_possible : ∃ vs vi vn : Bool,
    ((vi && vn) && (!((!vs) && (vi && (!vn))))) = true := by
  exact ⟨false, true, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vs vi vn ve : Bool,
    ((!((!vs) && (vi && (!vn)))) && ((!vs) && ((!vi) && (vn && ve)))) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vs vi vn ve : Bool) :
    ((vi && vn) && (!((!vs) && (vi && (!vn)))) && ((!vs) && ((!vi) && (vn && ve)))) = false := by
  first
  | grind
  | (revert vs vi vn ve; decide +kernel)

end Philosophy.Tests.Boolean.Grue
