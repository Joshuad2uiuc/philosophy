module

import Init

/-!
# Van Inwagen · The consequence argument

Can visible actions conceal failure of transfer?

One nontrivial act. Outcomes P and L are each available and match only the past and only the
laws, respectively. A joint match J, when available, agrees with actuality on both observed
features. A further unavailable history differs visibly. Only the stipulated reports are tested.

## Boolean variables

* `vp` — P matches actual hand movement
* `vl` — L matches hand movement
* `vj` — act also admits J
* `va` — P matches actual spoken word
* `vb` — L matches word
* `vs` — act admits another outcome differing on both and matching neither past nor laws

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* hand — `(p ∧ l)`
* split — `¬j`

Initial goal G — `(j ∨ (p ∨ l))`

* P1 (allow) — `((¬j ∧ (p ∧ ¬l)) ∧ (¬a ∧ b))`
* P2 (allow) — `((¬j ∧ ¬s) ∧ ((p ∧ l) ∧ (a ∧ b)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ConsequenceArgument

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vp vl vj : Bool,
    ((vp && vl) && (!vj)) = true := by
  exact ⟨true, true, false, by decide⟩

theorem r0_conclusion_excluded (vp vl vj : Bool) :
    (((vp && vl) && (!vj)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj; decide +kernel)

theorem r0_probe1_excluded (vp vl vj va vb : Bool) :
    (((vp && vl) && (!vj)) && (((!vj) && (vp && (!vl))) && ((!va) && vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r0_probe2_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (!vj)) && (((!vj) && (!vs)) && ((vp && vl) && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

-- Round 1. Test the goal j.

theorem r1_premises_witness : ∃ vp vl vj : Bool,
    ((vp && vl) && (!vj)) = true := by
  exact ⟨true, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ vp vl vj : Bool,
    (((vp && vl) && (!vj)) && (!vj)) = true := by
  exact ⟨true, true, false, by decide⟩

theorem r1_original_excluded (vp vl vj : Bool) :
    (((vp && vl) && (!vj)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj; decide +kernel)

theorem r1_probe1_excluded (vp vl vj va vb : Bool) :
    (((vp && vl) && (!vj)) && (((!vj) && (vp && (!vl))) && ((!va) && vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r1_probe2_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (!vj)) && (((!vj) && (!vs)) && ((vp && vl) && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

-- Round 2. Test the goal ((j ∨ (p ∨ l)) ∧ (j ∨ (a ∨ b))).

theorem r2_premises_witness : ∃ vp vl vj : Bool,
    ((vp && vl) && (!vj)) = true := by
  exact ⟨true, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ vp vl vj va vb : Bool,
    (((vp && vl) && (!vj)) && (!((vj || (vp || vl)) && (vj || (va || vb))))) = true := by
  exact ⟨true, true, false, false, false, by decide⟩

theorem r2_original_excluded (vp vl vj : Bool) :
    (((vp && vl) && (!vj)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj; decide +kernel)

theorem r2_probe1_excluded (vp vl vj va vb : Bool) :
    (((vp && vl) && (!vj)) && (((!vj) && (vp && (!vl))) && ((!va) && vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r2_probe2_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (!vj)) && (((!vj) && (!vs)) && ((vp && vl) && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

-- Round 3. Set the speech premise to b.

theorem r3_premises_witness : ∃ vp vl vj vb : Bool,
    ((vp && vl) && (!vj) && vb) = true := by
  exact ⟨true, true, false, true, by decide⟩

theorem r3_conclusion_excluded (vp vl vj va vb : Bool) :
    (((vp && vl) && (!vj) && vb) && (!((vj || (vp || vl)) && (vj || (va || vb))))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r3_original_excluded (vp vl vj vb : Bool) :
    (((vp && vl) && (!vj) && vb) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj vb; decide +kernel)

theorem r3_probe1_excluded (vp vl vj va vb : Bool) :
    (((vp && vl) && (!vj) && vb) && (((!vj) && (vp && (!vl))) && ((!va) && vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r3_probe2_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (!vj) && vb) && (((!vj) && (!vs)) && ((vp && vl) && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

-- Round 4. Set the hand premise to (p ∧ ¬l).

theorem r4_premises_witness : ∃ vp vl vj vb : Bool,
    ((vp && (!vl)) && (!vj) && vb) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem r4_conclusion_excluded (vp vl vj va vb : Bool) :
    (((vp && (!vl)) && (!vj) && vb) && (!((vj || (vp || vl)) && (vj || (va || vb))))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r4_original_excluded (vp vl vj vb : Bool) :
    (((vp && (!vl)) && (!vj) && vb) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj vb; decide +kernel)

theorem r4_probe1_witness : ∃ vp vl vj va vb : Bool,
    (((vp && (!vl)) && (!vj) && vb) && (((!vj) && (vp && (!vl))) && ((!va) && vb))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem r4_probe2_excluded (vp vl vj va vb vs : Bool) :
    (((vp && (!vl)) && (!vj) && vb) && (((!vj) && (!vs)) && ((vp && vl) && (va &&
      vb)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

-- Round 5. Set the speech premise to (¬a ∧ b).

theorem r5_premises_witness : ∃ vp vl vj va vb : Bool,
    ((vp && (!vl)) && (!vj) && ((!va) && vb)) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem r5_conclusion_excluded (vp vl vj va vb : Bool) :
    (((vp && (!vl)) && (!vj) && ((!va) && vb)) && (!((vj || (vp || vl)) && (vj || (va
      || vb))))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r5_original_excluded (vp vl vj va vb : Bool) :
    (((vp && (!vl)) && (!vj) && ((!va) && vb)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r5_probe1_witness : ∃ vp vl vj va vb : Bool,
    (((vp && (!vl)) && (!vj) && ((!va) && vb)) && (((!vj) && (vp && (!vl))) && ((!va)
      && vb))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem r5_probe2_excluded (vp vl vj va vb vs : Bool) :
    (((vp && (!vl)) && (!vj) && ((!va) && vb)) && (((!vj) && (!vs)) && ((vp && vl) &&
      (va && vb)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

-- Round 6. Test the goal (j ∨ ((p ∧ a) ∨ (l ∧ b))).

theorem r6_premises_witness : ∃ vp vl vj va vb : Bool,
    ((vp && (!vl)) && (!vj) && ((!va) && vb)) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ vp vl vj va vb : Bool,
    (((vp && (!vl)) && (!vj) && ((!va) && vb)) && (!(vj || ((vp && va) || (vl &&
      vb))))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem r6_original_excluded (vp vl vj va vb : Bool) :
    (((vp && (!vl)) && (!vj) && ((!va) && vb)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r6_probe1_witness : ∃ vp vl vj va vb : Bool,
    (((vp && (!vl)) && (!vj) && ((!va) && vb)) && (((!vj) && (vp && (!vl))) && ((!va)
      && vb))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem r6_probe2_excluded (vp vl vj va vb vs : Bool) :
    (((vp && (!vl)) && (!vj) && ((!va) && vb)) && (((!vj) && (!vs)) && ((vp && vl) &&
      (va && vb)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

-- Round 7. Set the speech premise to (a ∧ b).

theorem r7_premises_witness : ∃ vp vl vj va vb : Bool,
    ((vp && (!vl)) && (!vj) && (va && vb)) = true := by
  exact ⟨true, false, false, true, true, by decide⟩

theorem r7_conclusion_excluded (vp vl vj va vb : Bool) :
    (((vp && (!vl)) && (!vj) && (va && vb)) && (!(vj || ((vp && va) || (vl && vb))))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r7_original_excluded (vp vl vj va vb : Bool) :
    (((vp && (!vl)) && (!vj) && (va && vb)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r7_probe1_excluded (vp vl vj va vb : Bool) :
    (((vp && (!vl)) && (!vj) && (va && vb)) && (((!vj) && (vp && (!vl))) && ((!va) &&
      vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r7_probe2_excluded (vp vl vj va vb vs : Bool) :
    (((vp && (!vl)) && (!vj) && (va && vb)) && (((!vj) && (!vs)) && ((vp && vl) && (va
      && vb)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

-- Round 8. Test the goal ((p ∧ a) ∧ ((l ∧ b) ∧ ¬s)).

theorem r8_premises_witness : ∃ vp vl vj va vb : Bool,
    ((vp && (!vl)) && (!vj) && (va && vb)) = true := by
  exact ⟨true, false, false, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && (!vl)) && (!vj) && (va && vb)) && (!((vp && va) && ((vl && vb) &&
      (!vs))))) = true := by
  exact ⟨true, false, false, true, true, false, by decide⟩

theorem r8_original_excluded (vp vl vj va vb : Bool) :
    (((vp && (!vl)) && (!vj) && (va && vb)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r8_probe1_excluded (vp vl vj va vb : Bool) :
    (((vp && (!vl)) && (!vj) && (va && vb)) && (((!vj) && (vp && (!vl))) && ((!va) &&
      vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r8_probe2_excluded (vp vl vj va vb vs : Bool) :
    (((vp && (!vl)) && (!vj) && (va && vb)) && (((!vj) && (!vs)) && ((vp && vl) && (va
      && vb)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

-- Round 9. Set the hand premise to (p ∧ l).

theorem r9_premises_witness : ∃ vp vl vj va vb : Bool,
    ((vp && vl) && (!vj) && (va && vb)) = true := by
  exact ⟨true, true, false, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (!vj) && (va && vb)) && (!((vp && va) && ((vl && vb) && (!vs))))) = true := by
  exact ⟨true, true, false, true, true, true, by decide⟩

theorem r9_original_excluded (vp vl vj va vb : Bool) :
    (((vp && vl) && (!vj) && (va && vb)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r9_probe1_excluded (vp vl vj va vb : Bool) :
    (((vp && vl) && (!vj) && (va && vb)) && (((!vj) && (vp && (!vl))) && ((!va) &&
      vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem r9_probe2_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (!vj) && (va && vb)) && (((!vj) && (!vs)) && ((vp && vl) && (va &&
      vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

-- Round 10. Set the extra premise to ¬s.

theorem r10_premises_witness : ∃ vp vl vj va vb vs : Bool,
    ((vp && vl) && (!vj) && (va && vb) && (!vs)) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem r10_conclusion_excluded (vp vl vj va vb vs : Bool) :
    (((vp && vl) && (!vj) && (va && vb) && (!vs)) && (!((vp && va) && ((vl && vb) &&
      (!vs))))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

theorem r10_original_excluded (vp vl vj va vb vs : Bool) :
    (((vp && vl) && (!vj) && (va && vb) && (!vs)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

theorem r10_probe1_excluded (vp vl vj va vb vs : Bool) :
    (((vp && vl) && (!vj) && (va && vb) && (!vs)) && (((!vj) && (vp && (!vl))) &&
      ((!va) && vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

theorem r10_probe2_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (!vj) && (va && vb) && (!vs)) && (((!vj) && (!vs)) && ((vp && vl)
      && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

-- Round 11. Test the goal j.

theorem r11_premises_witness : ∃ vp vl vj va vb vs : Bool,
    ((vp && vl) && (!vj) && (va && vb) && (!vs)) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (!vj) && (va && vb) && (!vs)) && (!vj)) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem r11_original_excluded (vp vl vj va vb vs : Bool) :
    (((vp && vl) && (!vj) && (va && vb) && (!vs)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

theorem r11_probe1_excluded (vp vl vj va vb vs : Bool) :
    (((vp && vl) && (!vj) && (va && vb) && (!vs)) && (((!vj) && (vp && (!vl))) &&
      ((!va) && vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

theorem r11_probe2_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (!vj) && (va && vb) && (!vs)) && (((!vj) && (!vs)) && ((vp && vl)
      && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

-- Round 12. Remove the split premise.

theorem r12_premises_witness : ∃ vp vl va vb vs : Bool,
    ((vp && vl) && (va && vb) && (!vs)) = true := by
  exact ⟨true, true, true, true, false, by decide⟩

theorem r12_conclusion_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (va && vb) && (!vs)) && (!vj)) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem r12_original_excluded (vp vl vj va vb vs : Bool) :
    (((vp && vl) && (va && vb) && (!vs)) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

theorem r12_probe1_excluded (vp vl vj va vb vs : Bool) :
    (((vp && vl) && (va && vb) && (!vs)) && (((!vj) && (vp && (!vl))) && ((!va) &&
      vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb vs; decide +kernel)

theorem r12_probe2_witness : ∃ vp vl vj va vb vs : Bool,
    (((vp && vl) && (va && vb) && (!vs)) && (((!vj) && (!vs)) && ((vp && vl) && (va &&
      vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vp vl vj : Bool,
    ((vj || (vp || vl))) = true := by
  exact ⟨true, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vp vl vj va vb : Bool,
    ((((!vj) && (vp && (!vl))) && ((!va) && vb))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem p2_for_p2_possible : ∃ vp vl vj va vb vs : Bool,
    ((((!vj) && (!vs)) && ((vp && vl) && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vp vl vj va vb : Bool,
    ((vj || (vp || vl)) && (((!vj) && (vp && (!vl))) && ((!va) && vb))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem g_p2_for_p2_possible : ∃ vp vl vj va vb vs : Bool,
    ((vj || (vp || vl)) && (((!vj) && (!vs)) && ((vp && vl) && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vp vl vj va vb : Bool,
    ((((!vj) && (vp && (!vl))) && ((!va) && vb))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem p1_p2_for_p2_possible : ∃ vp vl vj va vb vs : Bool,
    ((((!vj) && (!vs)) && ((vp && vl) && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vp vl vj va vb : Bool,
    ((vj || (vp || vl)) && (((!vj) && (vp && (!vl))) && ((!va) && vb))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem g_p1_p2_for_p2_possible : ∃ vp vl vj va vb vs : Bool,
    ((vj || (vp || vl)) && (((!vj) && (!vs)) && ((vp && vl) && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

-- Combined premises using round 0 as the reference. Test G and the raw probe patterns.
-- hand — p
-- split — ¬j

theorem combined_possible : ∃ vp vj : Bool,
    (vp && (!vj)) = true := by
  exact ⟨true, false, by decide⟩

theorem combined_failure_impossible (vp vl vj : Bool) :
    (vp && (!vj) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj; decide +kernel)

theorem combined_p1_possible : ∃ vp vl vj va vb : Bool,
    (vp && (!vj) && (((!vj) && (vp && (!vl))) && ((!va) && vb))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem combined_p2_possible : ∃ vp vl vj va vb vs : Bool,
    (vp && (!vj) && (((!vj) && (!vs)) && ((vp && vl) && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

-- Reversion 1. Restore hand to (p ∧ l). Keep the other combined premises.

theorem revert1_possible : ∃ vp vl vj : Bool,
    ((vp && vl) && (!vj)) = true := by
  exact ⟨true, true, false, by decide⟩

theorem revert1_failure_impossible (vp vl vj : Bool) :
    ((vp && vl) && (!vj) && (!(vj || (vp || vl)))) = false := by
  first
  | grind
  | (revert vp vl vj; decide +kernel)

theorem revert1_p1_impossible (vp vl vj va vb : Bool) :
    ((vp && vl) && (!vj) && (((!vj) && (vp && (!vl))) && ((!va) && vb))) = false := by
  first
  | grind
  | (revert vp vl vj va vb; decide +kernel)

theorem revert1_p2_possible : ∃ vp vl vj va vb vs : Bool,
    ((vp && vl) && (!vj) && (((!vj) && (!vs)) && ((vp && vl) && (va && vb)))) = true := by
  exact ⟨true, true, false, true, true, false, by decide⟩

end Philosophy.Tests.Boolean.ConsequenceArgument
