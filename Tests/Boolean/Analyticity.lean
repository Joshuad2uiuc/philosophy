module

import Init

/-!
# Quine · The attack on analyticity

Will an enlarged lexicon keep bachelor and unmarried man together?

Fix the old married person and bachelor and all old extensions. Vary only a third person.
Agreement here is pointwise in this enlarged population, with no test of arbitrary modal
contexts.

## Boolean variables

* `vb` — new person is a bachelor
* `vm` — new person is a man
* `vw` — new person is married
* `va` — new person is an adult
* `vv` — new person has taken an excluding vow
* `vr` — registry lists this person as eligible

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* exclude — `b → ¬w`
* kind — `b → m`

Initial goal G — `b ↔ (m ∧ ¬w)`

* P1 (allow) — `(m ∧ ¬w) ∧ ¬b`
* P2 (forbid) — `b ∧ w`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Analyticity

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vb vm vw : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm)) = true := by
  exact ⟨false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vb vm vw : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm)) && (!(vb == (vm && (!vw))))) = true := by
  exact ⟨false, true, false, by decide⟩

theorem r0_probe1_witness : ∃ vb vm vw : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm)) && ((vm && (!vw)) && (!vb))) = true := by
  exact ⟨false, true, false, by decide⟩

theorem r0_probe2_excluded (vb vm vw : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm)) && (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw; decide +kernel)

-- Round 1. Set the entrant premise to m ∧ ¬w.

theorem r1_premises_witness : ∃ vb vm vw : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw))) = true := by
  exact ⟨false, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ vb vm vw : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw))) && (!(vb == (vm && (!vw))))) = true := by
  exact ⟨false, true, false, by decide⟩

theorem r1_probe1_witness : ∃ vb vm vw : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw))) && ((vm && (!vw)) && (!vb))) = true := by
  exact ⟨false, true, false, by decide⟩

theorem r1_probe2_excluded (vb vm vw : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw))) && (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw; decide +kernel)

-- Round 2. Set the maturity premise to a.

theorem r2_premises_witness : ∃ vb vm vw va : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va) = true := by
  exact ⟨false, true, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ vb vm vw va : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va) && (!(vb == (vm &&
      (!vw))))) = true := by
  exact ⟨false, true, false, true, by decide⟩

theorem r2_probe1_witness : ∃ vb vm vw va : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va) && ((vm && (!vw)) &&
      (!vb))) = true := by
  exact ⟨false, true, false, true, by decide⟩

theorem r2_probe2_excluded (vb vm vw va : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va) && (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw va; decide +kernel)

-- Round 3. Set the civil premise to b → ¬v.

theorem r3_premises_witness : ∃ vb vm vw va vv : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv))) = true := by
  exact ⟨false, true, false, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vb vm vw va vv : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv))) &&
      (!(vb == (vm && (!vw))))) = true := by
  exact ⟨false, true, false, true, false, by decide⟩

theorem r3_probe1_witness : ∃ vb vm vw va vv : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv))) &&
      ((vm && (!vw)) && (!vb))) = true := by
  exact ⟨false, true, false, true, false, by decide⟩

theorem r3_probe2_excluded (vb vm vw va vv : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv))) &&
      (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw va vv; decide +kernel)

-- Round 4. Set the register premise to ((m ∧ ¬w) ∧ a) → r.

theorem r4_premises_witness : ∃ vb vm vw va vv vr : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr)) = true := by
  exact ⟨false, true, false, true, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr)) && (!(vb == (vm && (!vw))))) = true := by
  exact ⟨false, true, false, true, false, true, by decide⟩

theorem r4_probe1_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr)) && ((vm && (!vw)) && (!vb))) = true := by
  exact ⟨false, true, false, true, false, true, by decide⟩

theorem r4_probe2_excluded (vb vm vw va vv vr : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr)) && (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw va vv vr; decide +kernel)

-- Round 5. Set the admission premise to (r ∧ ¬v) → b.

theorem r5_premises_witness : ∃ vb vm vw va vv vr : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) = true := by
  exact ⟨true, true, false, true, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb == (vm &&
      (!vw))))) = true := by
  exact ⟨false, true, false, true, true, true, by decide⟩

theorem r5_probe1_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && ((vm && (!vw))
      && (!vb))) = true := by
  exact ⟨false, true, false, true, true, true, by decide⟩

theorem r5_probe2_excluded (vb vm vw va vv vr : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw va vv vr; decide +kernel)

-- Round 6. Test the goal b ↔ ((m ∧ ¬w) ∧ ¬v).

theorem r6_premises_witness : ∃ vb vm vw va vv vr : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) = true := by
  exact ⟨true, true, false, true, false, true, by decide⟩

theorem r6_conclusion_excluded (vb vm vw va vv vr : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb == ((vm
      && (!vw)) && (!vv))))) = false := by
  first
  | grind
  | (revert vb vm vw va vv vr; decide +kernel)

theorem r6_original_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb == (vm &&
      (!vw))))) = true := by
  exact ⟨false, true, false, true, true, true, by decide⟩

theorem r6_probe1_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && ((vm && (!vw))
      && (!vb))) = true := by
  exact ⟨false, true, false, true, true, true, by decide⟩

theorem r6_probe2_excluded (vb vm vw va vv vr : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && va && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw va vv vr; decide +kernel)

-- Round 7. Remove the maturity premise.

theorem r7_premises_witness : ∃ vb vm vw va vv vr : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || (!vv)) && ((!((vm
      && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb == ((vm
      && (!vw)) && (!vv))))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r7_original_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb == (vm &&
      (!vw))))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r7_probe1_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && ((vm && (!vw))
      && (!vb))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r7_probe2_excluded (vb vm vw va vv vr : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || (!vv)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw va vv vr; decide +kernel)

-- Round 8. Set the civil premise to b → (¬v ∧ a).

theorem r8_premises_witness : ∃ vb vm vw va vv vr : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || ((!vv) && va)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || ((!vv) && va))
      && ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb ==
      ((vm && (!vw)) && (!vv))))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r8_original_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || ((!vv) && va))
      && ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb == (vm
      && (!vw))))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r8_probe1_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || ((!vv) && va))
      && ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && ((vm &&
      (!vw)) && (!vb))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r8_probe2_excluded (vb vm vw va vv vr : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || ((!vv) && va))
      && ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw va vv vr; decide +kernel)

-- Round 9. Test the goal b ↔ (((m ∧ ¬w) ∧ ¬v) ∧ a).

theorem r9_premises_witness : ∃ vb vm vw va vv vr : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || ((!vv) && va)) &&
      ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vb vm vw va vv vr : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || ((!vv) && va))
      && ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb ==
      (((vm && (!vw)) && (!vv)) && va)))) = false := by
  first
  | grind
  | (revert vb vm vw va vv vr; decide +kernel)

theorem r9_original_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || ((!vv) && va))
      && ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb == (vm
      && (!vw))))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || ((!vv) && va))
      && ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && ((vm &&
      (!vw)) && (!vb))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r9_probe2_excluded (vb vm vw va vv vr : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && (vm && (!vw)) && ((!vb) || ((!vv) && va))
      && ((!((vm && (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw va vv vr; decide +kernel)

-- Round 10. Remove the entrant premise.

theorem r10_premises_witness : ∃ vb vm vw va vv vr : Bool,
    (((!vb) || (!vw)) && ((!vb) || vm) && ((!vb) || ((!vv) && va)) && ((!((vm &&
      (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r10_conclusion_excluded (vb vm vw va vv vr : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && ((!vb) || ((!vv) && va)) && ((!((vm &&
      (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb == (((vm && (!vw))
      && (!vv)) && va)))) = false := by
  first
  | grind
  | (revert vb vm vw va vv vr; decide +kernel)

theorem r10_original_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && ((!vb) || ((!vv) && va)) && ((!((vm &&
      (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (!(vb == (vm && (!vw))))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vb vm vw va vv vr : Bool,
    ((((!vb) || (!vw)) && ((!vb) || vm) && ((!vb) || ((!vv) && va)) && ((!((vm &&
      (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && ((vm && (!vw)) && (!vb))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r10_probe2_excluded (vb vm vw va vv vr : Bool) :
    ((((!vb) || (!vw)) && ((!vb) || vm) && ((!vb) || ((!vv) && va)) && ((!((vm &&
      (!vw)) && va)) || vr) && ((!(vr && (!vv))) || vb)) && (vb && vw)) = false := by
  first
  | grind
  | (revert vb vm vw va vv vr; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vb vm vw : Bool,
    ((vb == (vm && (!vw)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vb vm vw : Bool,
    (((vm && (!vw)) && (!vb))) = true := by
  exact ⟨false, true, false, by decide⟩

theorem p2_possible : ∃ vb vw : Bool,
    ((!(vb && vw))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_impossible (vb vm vw : Bool) :
    ((vb == (vm && (!vw))) && ((vm && (!vw)) && (!vb))) = false := by
  first
  | grind
  | (revert vb vm vw; decide +kernel)

theorem g_p2_possible : ∃ vb vm vw : Bool,
    ((vb == (vm && (!vw))) && (!(vb && vw))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vb vm vw : Bool,
    ((!(vb && vw)) && ((vm && (!vw)) && (!vb))) = true := by
  exact ⟨false, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vb vm vw : Bool) :
    ((vb == (vm && (!vw))) && (!(vb && vw)) && ((vm && (!vw)) && (!vb))) = false := by
  first
  | grind
  | (revert vb vm vw; decide +kernel)

end Philosophy.Tests.Boolean.Analyticity
