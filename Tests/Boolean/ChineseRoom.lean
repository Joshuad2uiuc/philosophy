module

import Init

/-!
# Searle · The Chinese Room

Could the two rooms rely on different understanders?

Both layouts run the same successful script. The ordinary candidates are layout-specific. Each
may also host a guest. Identity between guest tokens is an extra condition for a single
continuing subject.

## Boolean variables

* `vo` — operator understands
* `vl` — ledger system understands
* `vm` — memorized process understands
* `va` — ledger guest understands
* `vb` — memory guest understands
* `vr` — ledger organization qualifies a guest
* `vs` — memory organization qualifies a guest
* `vi` — guest tokens belong to one continuing subject

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* denial — `¬o`
* transfer — `m → o`
* preservation — `l → m`
* scope — `¬r ∧ s`

Initial goal G — `¬((l ∨ (a ∧ r)) ∧ (m ∨ (b ∧ s)))`

* P1 (allow) — `(¬o ∧ ¬i) ∧ ((a ∧ r) ∧ (b ∧ s))`
* P2 (forbid) — `m ∧ ¬o`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ChineseRoom

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vo vl vm vr vs : Bool,
    ((!vo) && ((!vm) || vo) && ((!vl) || vm) && ((!vr) && vs)) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem r0_conclusion_excluded (vo vl vm va vb vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && ((!vl) || vm) && ((!vr) && vs)) && (!(!((vl || (va &&
      vr)) && (vm || (vb && vs)))))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs; decide +kernel)

theorem r0_probe1_excluded (vo vl vm va vb vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && ((!vl) || vm) && ((!vr) && vs)) && (((!vo) && (!vi))
      && ((va && vr) && (vb && vs)))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs vi; decide +kernel)

theorem r0_probe2_excluded (vo vl vm vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && ((!vl) || vm) && ((!vr) && vs)) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vl vm vr vs; decide +kernel)

-- Round 1. Remove the preservation premise.

theorem r1_premises_witness : ∃ vo vm vr vs : Bool,
    ((!vo) && ((!vm) || vo) && ((!vr) && vs)) = true := by
  exact ⟨false, false, false, true, by decide⟩

theorem r1_conclusion_witness : ∃ vo vl vm va vb vr vs : Bool,
    (((!vo) && ((!vm) || vo) && ((!vr) && vs)) && (!(!((vl || (va && vr)) && (vm ||
      (vb && vs)))))) = true := by
  exact ⟨false, true, false, false, true, false, true, by decide⟩

theorem r1_probe1_excluded (vo vm va vb vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && ((!vr) && vs)) && (((!vo) && (!vi)) && ((va && vr) &&
      (vb && vs)))) = false := by
  first
  | grind
  | (revert vo vm va vb vr vs vi; decide +kernel)

theorem r1_probe2_excluded (vo vm vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && ((!vr) && vs)) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vm vr vs; decide +kernel)

-- Round 2. Test the goal ¬(i ∧ ((a ∧ r) ∧ (b ∧ s))).

theorem r2_premises_witness : ∃ vo vm vr vs : Bool,
    ((!vo) && ((!vm) || vo) && ((!vr) && vs)) = true := by
  exact ⟨false, false, false, true, by decide⟩

theorem r2_conclusion_excluded (vo vm va vb vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && ((!vr) && vs)) && (!(!(vi && ((va && vr) && (vb &&
      vs)))))) = false := by
  first
  | grind
  | (revert vo vm va vb vr vs vi; decide +kernel)

theorem r2_original_witness : ∃ vo vl vm va vb vr vs : Bool,
    (((!vo) && ((!vm) || vo) && ((!vr) && vs)) && (!(!((vl || (va && vr)) && (vm ||
      (vb && vs)))))) = true := by
  exact ⟨false, true, false, false, true, false, true, by decide⟩

theorem r2_probe1_excluded (vo vm va vb vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && ((!vr) && vs)) && (((!vo) && (!vi)) && ((va && vr) &&
      (vb && vs)))) = false := by
  first
  | grind
  | (revert vo vm va vb vr vs vi; decide +kernel)

theorem r2_probe2_excluded (vo vm vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && ((!vr) && vs)) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vm vr vs; decide +kernel)

-- Round 3. Set the scope premise to r ∧ s.

theorem r3_premises_witness : ∃ vo vm vr vs : Bool,
    ((!vo) && ((!vm) || vo) && (vr && vs)) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem r3_conclusion_witness : ∃ vo vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs)) && (!(!(vi && ((va && vr) && (vb &&
      vs)))))) = true := by
  exact ⟨false, false, true, true, true, true, true, by decide⟩

theorem r3_original_witness : ∃ vo vl vm va vb vr vs : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs)) && (!(!((vl || (va && vr)) && (vm || (vb
      && vs)))))) = true := by
  exact ⟨false, true, false, false, true, true, true, by decide⟩

theorem r3_probe1_witness : ∃ vo vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs)) && (((!vo) && (!vi)) && ((va && vr) && (vb
      && vs)))) = true := by
  exact ⟨false, false, true, true, true, true, false, by decide⟩

theorem r3_probe2_excluded (vo vm vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs)) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vm vr vs; decide +kernel)

-- Round 4. Test the goal i ∧ ((a ∧ r) ∧ (b ∧ s)).

theorem r4_premises_witness : ∃ vo vm vr vs : Bool,
    ((!vo) && ((!vm) || vo) && (vr && vs)) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ vo vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs)) && (!(vi && ((va && vr) && (vb && vs))))) = true := by
  exact ⟨false, false, false, false, true, true, false, by decide⟩

theorem r4_original_witness : ∃ vo vl vm va vb vr vs : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs)) && (!(!((vl || (va && vr)) && (vm || (vb
      && vs)))))) = true := by
  exact ⟨false, true, false, false, true, true, true, by decide⟩

theorem r4_probe1_witness : ∃ vo vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs)) && (((!vo) && (!vi)) && ((va && vr) && (vb
      && vs)))) = true := by
  exact ⟨false, false, true, true, true, true, false, by decide⟩

theorem r4_probe2_excluded (vo vm vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs)) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vm vr vs; decide +kernel)

-- Round 5. Set the continuity premise to i.

theorem r5_premises_witness : ∃ vo vm vr vs vi : Bool,
    ((!vo) && ((!vm) || vo) && (vr && vs) && vi) = true := by
  exact ⟨false, false, true, true, true, by decide⟩

theorem r5_conclusion_witness : ∃ vo vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi) && (!(vi && ((va && vr) && (vb &&
      vs))))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r5_original_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi) && (!(!((vl || (va && vr)) && (vm ||
      (vb && vs)))))) = true := by
  exact ⟨false, true, false, false, true, true, true, true, by decide⟩

theorem r5_probe1_excluded (vo vm va vb vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi) && (((!vo) && (!vi)) && ((va && vr)
      && (vb && vs)))) = false := by
  first
  | grind
  | (revert vo vm va vb vr vs vi; decide +kernel)

theorem r5_probe2_excluded (vo vm vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vm vr vs vi; decide +kernel)

-- Round 6. Set the stability premise to a ↔ b.

theorem r6_premises_witness : ∃ vo vm va vb vr vs vi : Bool,
    ((!vo) && ((!vm) || vo) && (vr && vs) && vi && (va == vb)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ vo vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi && (va == vb)) && (!(vi && ((va &&
      vr) && (vb && vs))))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r6_original_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi && (va == vb)) && (!(!((vl || (va &&
      vr)) && (vm || (vb && vs)))))) = true := by
  exact ⟨false, false, false, true, true, true, true, true, by decide⟩

theorem r6_probe1_excluded (vo vm va vb vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi && (va == vb)) && (((!vo) && (!vi))
      && ((va && vr) && (vb && vs)))) = false := by
  first
  | grind
  | (revert vo vm va vb vr vs vi; decide +kernel)

theorem r6_probe2_excluded (vo vm va vb vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi && (va == vb)) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vm va vb vr vs vi; decide +kernel)

-- Round 7. Set the local premise to (l ∨ (a ∧ r)) ∧ (m ∨ (b ∧ s)).

theorem r7_premises_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    ((!vo) && ((!vm) || vo) && (vr && vs) && vi && (va == vb) && ((vl || (va && vr))
      && (vm || (vb && vs)))) = true := by
  exact ⟨false, false, false, true, true, true, true, true, by decide⟩

theorem r7_conclusion_excluded (vo vl vm va vb vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi && (va == vb) && ((vl || (va && vr))
      && (vm || (vb && vs)))) && (!(vi && ((va && vr) && (vb && vs))))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs vi; decide +kernel)

theorem r7_original_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi && (va == vb) && ((vl || (va && vr))
      && (vm || (vb && vs)))) && (!(!((vl || (va && vr)) && (vm || (vb && vs)))))) = true := by
  exact ⟨false, false, false, true, true, true, true, true, by decide⟩

theorem r7_probe1_excluded (vo vl vm va vb vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi && (va == vb) && ((vl || (va && vr))
      && (vm || (vb && vs)))) && (((!vo) && (!vi)) && ((va && vr) && (vb && vs)))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs vi; decide +kernel)

theorem r7_probe2_excluded (vo vl vm va vb vr vs vi : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && vi && (va == vb) && ((vl || (va && vr))
      && (vm || (vb && vs)))) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs vi; decide +kernel)

-- Round 8. Remove the continuity premise.

theorem r8_premises_witness : ∃ vo vl vm va vb vr vs : Bool,
    ((!vo) && ((!vm) || vo) && (vr && vs) && (va == vb) && ((vl || (va && vr)) && (vm
      || (vb && vs)))) = true := by
  exact ⟨false, false, false, true, true, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && (va == vb) && ((vl || (va && vr)) && (vm
      || (vb && vs)))) && (!(vi && ((va && vr) && (vb && vs))))) = true := by
  exact ⟨false, false, false, true, true, true, true, false, by decide⟩

theorem r8_original_witness : ∃ vo vl vm va vb vr vs : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && (va == vb) && ((vl || (va && vr)) && (vm
      || (vb && vs)))) && (!(!((vl || (va && vr)) && (vm || (vb && vs)))))) = true := by
  exact ⟨false, false, false, true, true, true, true, by decide⟩

theorem r8_probe1_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && (va == vb) && ((vl || (va && vr)) && (vm
      || (vb && vs)))) && (((!vo) && (!vi)) && ((va && vr) && (vb && vs)))) = true := by
  exact ⟨false, false, false, true, true, true, true, false, by decide⟩

theorem r8_probe2_excluded (vo vl vm va vb vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && (va == vb) && ((vl || (va && vr)) && (vm
      || (vb && vs)))) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs; decide +kernel)

-- Round 9. Remove the stability premise.

theorem r9_premises_witness : ∃ vo vl vm va vb vr vs : Bool,
    ((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs)))) = true := by
  exact ⟨false, true, false, false, true, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs)))) && (!(vi && ((va && vr) && (vb && vs))))) = true := by
  exact ⟨false, true, false, false, true, true, true, false, by decide⟩

theorem r9_original_witness : ∃ vo vl vm va vb vr vs : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs)))) && (!(!((vl || (va && vr)) && (vm || (vb && vs)))))) = true := by
  exact ⟨false, true, false, false, true, true, true, by decide⟩

theorem r9_probe1_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs)))) && (((!vo) && (!vi)) && ((va && vr) && (vb && vs)))) = true := by
  exact ⟨false, false, false, true, true, true, true, false, by decide⟩

theorem r9_probe2_excluded (vo vl vm va vb vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs)))) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs; decide +kernel)

-- Round 10. Set the preservation premise to l → m.

theorem r10_premises_witness : ∃ vo vl vm va vb vr vs : Bool,
    ((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs))) && ((!vl) || vm)) = true := by
  exact ⟨false, false, false, true, true, true, true, by decide⟩

theorem r10_conclusion_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs))) && ((!vl) || vm)) && (!(vi && ((va && vr) && (vb && vs))))) = true := by
  exact ⟨false, false, false, true, true, true, true, false, by decide⟩

theorem r10_original_witness : ∃ vo vl vm va vb vr vs : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs))) && ((!vl) || vm)) && (!(!((vl || (va && vr)) && (vm || (vb && vs)))))) = true := by
  exact ⟨false, false, false, true, true, true, true, by decide⟩

theorem r10_probe1_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs))) && ((!vl) || vm)) && (((!vo) && (!vi)) && ((va && vr) && (vb && vs)))) = true := by
  exact ⟨false, false, false, true, true, true, true, false, by decide⟩

theorem r10_probe2_excluded (vo vl vm va vb vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs))) && ((!vl) || vm)) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs; decide +kernel)

-- Round 11. Test the goal (a ∧ b) ∧ ¬l.

theorem r11_premises_witness : ∃ vo vl vm va vb vr vs : Bool,
    ((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs))) && ((!vl) || vm)) = true := by
  exact ⟨false, false, false, true, true, true, true, by decide⟩

theorem r11_conclusion_excluded (vo vl vm va vb vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs))) && ((!vl) || vm)) && (!((va && vb) && (!vl)))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs; decide +kernel)

theorem r11_original_witness : ∃ vo vl vm va vb vr vs : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs))) && ((!vl) || vm)) && (!(!((vl || (va && vr)) && (vm || (vb && vs)))))) = true := by
  exact ⟨false, false, false, true, true, true, true, by decide⟩

theorem r11_probe1_witness : ∃ vo vl vm va vb vr vs vi : Bool,
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs))) && ((!vl) || vm)) && (((!vo) && (!vi)) && ((va && vr) && (vb && vs)))) = true := by
  exact ⟨false, false, false, true, true, true, true, false, by decide⟩

theorem r11_probe2_excluded (vo vl vm va vb vr vs : Bool) :
    (((!vo) && ((!vm) || vo) && (vr && vs) && ((vl || (va && vr)) && (vm || (vb &&
      vs))) && ((!vl) || vm)) && (vm && (!vo))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vl vm va vb vr vs : Bool,
    ((!((vl || (va && vr)) && (vm || (vb && vs))))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vo va vb vr vs vi : Bool,
    ((((!vo) && (!vi)) && ((va && vr) && (vb && vs)))) = true := by
  exact ⟨false, true, true, true, true, false, by decide⟩

theorem p2_possible : ∃ vo vm : Bool,
    ((!(vm && (!vo)))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_impossible (vo vl vm va vb vr vs vi : Bool) :
    ((!((vl || (va && vr)) && (vm || (vb && vs)))) && (((!vo) && (!vi)) && ((va && vr)
      && (vb && vs)))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs vi; decide +kernel)

theorem g_p2_possible : ∃ vo vl vm va vb vr vs : Bool,
    ((!((vl || (va && vr)) && (vm || (vb && vs)))) && (!(vm && (!vo)))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vo vm va vb vr vs vi : Bool,
    ((!(vm && (!vo))) && (((!vo) && (!vi)) && ((va && vr) && (vb && vs)))) = true := by
  exact ⟨false, false, true, true, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vo vl vm va vb vr vs vi : Bool) :
    ((!((vl || (va && vr)) && (vm || (vb && vs)))) && (!(vm && (!vo))) && (((!vo) &&
      (!vi)) && ((va && vr) && (vb && vs)))) = false := by
  first
  | grind
  | (revert vo vl vm va vb vr vs vi; decide +kernel)

end Philosophy.Tests.Boolean.ChineseRoom
