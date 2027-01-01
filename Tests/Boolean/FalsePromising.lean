module

import Init

/-!
# Kant · False promising

Will a misleading warning destroy the credit practice?

One actual needy deceiver and one honest routine applicant face one clerk. A single honest
exception may share the warning in the clerk’s information set. Repayment, utility and duty are
outside the test.

## Boolean variables

* `vu` — all actually needy applicants deceive
* `vn` — clerk recognizes need
* `vk` — clerk knows the rule
* `vh` — honest needy exception compatible with warning
* `vo` — honest routine offer could be confused with warned offer
* `vp` — sincerity possible for warned offer
* `vw` — compatible honest offers carry majority weight
* `vl` — clerk lends on warned promise
* `vb` — clerk finances separately identified routine offer

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* actual — `u ∧ n`
* factive — `k → u`
* exception — `k → ¬h`
* routine — `n → ¬o`
* possibilities — `p ↔ (h ∨ o)`
* weights — `w → p`
* policy — `l ↔ p`

Initial goal G — `¬l`

* P1 (allow) — `(h ∧ ¬w) ∧ (¬l ∧ b)`
* P2 (forbid) — `(k ∧ n) ∧ l`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.FalsePromising

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    ((vu && vn) && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh
      || vo)) && ((!vw) || vp) && (vl == vp)) = true := by
  exact ⟨true, true, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    (((vu && vn) && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp ==
      (vh || vo)) && ((!vw) || vp) && (vl == vp)) && (!(!vl))) = true := by
  exact ⟨true, true, false, true, false, true, false, true, by decide⟩

theorem r0_probe1_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    (((vu && vn) && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp ==
      (vh || vo)) && ((!vw) || vp) && (vl == vp)) && ((vh && (!vw)) && ((!vl) && vb))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

theorem r0_probe2_excluded (vu vn vk vh vo vp vw vl : Bool) :
    (((vu && vn) && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp ==
      (vh || vo)) && ((!vw) || vp) && (vl == vp)) && ((vk && vn) && vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

-- Round 1. Set the publicity premise to k.

theorem r1_premises_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    ((vu && vn) && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh
      || vo)) && ((!vw) || vp) && (vl == vp) && vk) = true := by
  exact ⟨true, true, true, false, false, false, false, false, by decide⟩

theorem r1_conclusion_excluded (vu vn vk vh vo vp vw vl : Bool) :
    (((vu && vn) && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp ==
      (vh || vo)) && ((!vw) || vp) && (vl == vp) && vk) && (!(!vl))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

theorem r1_probe1_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    (((vu && vn) && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp ==
      (vh || vo)) && ((!vw) || vp) && (vl == vp) && vk) && ((vh && (!vw)) && ((!vl) &&
      vb))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

theorem r1_probe2_excluded (vu vn vk vh vo vp vw vl : Bool) :
    (((vu && vn) && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp ==
      (vh || vo)) && ((!vw) || vp) && (vl == vp) && vk) && ((vk && vn) && vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

-- Round 2. Set the actual premise to u.

theorem r2_premises_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    (vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh || vo))
      && ((!vw) || vp) && (vl == vp) && vk) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && vk) && (!(!vl))) = true := by
  exact ⟨true, false, true, false, true, true, false, true, by decide⟩

theorem r2_probe1_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && vk) && ((vh && (!vw)) && ((!vl) && vb))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

theorem r2_probe2_excluded (vu vn vk vh vo vp vw vl : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && vk) && ((vk && vn) && vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

-- Round 3. Set the publicity premise to ¬k.

theorem r3_premises_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    (vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh || vo))
      && ((!vw) || vp) && (vl == vp) && (!vk)) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && (!vk)) && (!(!vl))) = true := by
  exact ⟨true, false, false, true, false, true, false, true, by decide⟩

theorem r3_probe1_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && (!vk)) && ((vh && (!vw)) && ((!vl) &&
      vb))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

theorem r3_probe2_excluded (vu vn vk vh vo vp vw vl : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && (!vk)) && ((vk && vn) && vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

-- Round 4. Set the evidence premise to ¬o.

theorem r4_premises_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    (vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh || vo))
      && ((!vw) || vp) && (vl == vp) && (!vk) && (!vo)) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && (!vk) && (!vo)) && (!(!vl))) = true := by
  exact ⟨true, false, false, true, false, true, false, true, by decide⟩

theorem r4_probe1_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && (!vk) && (!vo)) && ((vh && (!vw)) &&
      ((!vl) && vb))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

theorem r4_probe2_excluded (vu vn vk vh vo vp vw vl : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && (!vk) && (!vo)) && ((vk && vn) && vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

-- Round 5. Set the noise premise to h.

theorem r5_premises_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    (vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh || vo))
      && ((!vw) || vp) && (vl == vp) && (!vk) && (!vo) && vh) = true := by
  exact ⟨true, false, false, true, false, true, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && (!vk) && (!vo) && vh) && (!(!vl))) = true := by
  exact ⟨true, false, false, true, false, true, false, true, by decide⟩

theorem r5_probe1_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && (!vk) && (!vo) && vh) && ((vh && (!vw))
      && ((!vl) && vb))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

theorem r5_probe2_excluded (vu vn vk vh vo vp vw vl : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vp) && (!vk) && (!vo) && vh) && ((vk && vn) &&
      vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

-- Round 6. Set the policy premise to l ↔ w.

theorem r6_premises_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    (vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh || vo))
      && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh) = true := by
  exact ⟨true, false, false, true, false, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh) && (!(!vl))) = true := by
  exact ⟨true, false, false, true, false, true, true, true, by decide⟩

theorem r6_probe1_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh) && ((vh && (!vw))
      && ((!vl) && vb))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r6_probe2_excluded (vu vn vk vh vo vp vw vl : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh) && ((vk && vn) &&
      vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

-- Round 7. Set the rarity premise to ¬w.

theorem r7_premises_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    (vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh || vo))
      && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw)) = true := by
  exact ⟨true, false, false, true, false, true, false, false, by decide⟩

theorem r7_conclusion_excluded (vu vn vk vh vo vp vw vl : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw)) &&
      (!(!vl))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

theorem r7_probe1_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw)) && ((vh &&
      (!vw)) && ((!vl) && vb))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r7_probe2_excluded (vu vn vk vh vo vp vw vl : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw)) && ((vk &&
      vn) && vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

-- Round 8. Test the goal ¬l ∧ ¬b.

theorem r8_premises_witness : ∃ vu vn vk vh vo vp vw vl : Bool,
    (vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh || vo))
      && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw)) = true := by
  exact ⟨true, false, false, true, false, true, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw)) &&
      (!((!vl) && (!vb)))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r8_original_excluded (vu vn vk vh vo vp vw vl : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw)) &&
      (!(!vl))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

theorem r8_probe1_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw)) && ((vh &&
      (!vw)) && ((!vl) && vb))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r8_probe2_excluded (vu vn vk vh vo vp vw vl : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw)) && ((vk &&
      vn) && vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl; decide +kernel)

-- Round 9. Set the routinecredit premise to b.

theorem r9_premises_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    (vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh || vo))
      && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw) && vb) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r9_conclusion_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw) && vb) &&
      (!((!vl) && (!vb)))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r9_original_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw) && vb) &&
      (!(!vl))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

theorem r9_probe1_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw) && vb) &&
      ((vh && (!vw)) && ((!vl) && vb))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r9_probe2_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && (!vw) && vb) &&
      ((vk && vn) && vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

-- Round 10. Remove the rarity premise.

theorem r10_premises_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    (vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh || vo))
      && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && vb) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && vb) && (!((!vl)
      && (!vb)))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r10_original_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && vb) && (!(!vl))) = true := by
  exact ⟨true, false, false, true, false, true, true, true, true, by decide⟩

theorem r10_probe1_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && vb) && ((vh &&
      (!vw)) && ((!vl) && vb))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r10_probe2_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && vb) && ((vk &&
      vn) && vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

-- Round 11. Test the goal (¬w → ¬l) ∧ (b ∧ p).

theorem r11_premises_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    (vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh || vo))
      && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && vb) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r11_conclusion_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && vb) &&
      (!(((!(!vw)) || (!vl)) && (vb && vp)))) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

theorem r11_original_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && vb) && (!(!vl))) = true := by
  exact ⟨true, false, false, true, false, true, true, true, true, by decide⟩

theorem r11_probe1_witness : ∃ vu vn vk vh vo vp vw vl vb : Bool,
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && vb) && ((vh &&
      (!vw)) && ((!vl) && vb))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, true, by decide⟩

theorem r11_probe2_excluded (vu vn vk vh vo vp vw vl vb : Bool) :
    ((vu && ((!vk) || vu) && ((!vk) || (!vh)) && ((!vn) || (!vo)) && (vp == (vh ||
      vo)) && ((!vw) || vp) && (vl == vw) && (!vk) && (!vo) && vh && vb) && ((vk &&
      vn) && vl)) = false := by
  first
  | grind
  | (revert vu vn vk vh vo vp vw vl vb; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vl : Bool,
    ((!vl)) = true := by
  exact ⟨false, by decide⟩

theorem p1_for_p1_possible : ∃ vh vw vl vb : Bool,
    (((vh && (!vw)) && ((!vl) && vb))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem p2_possible : ∃ vn vk vl : Bool,
    ((!((vk && vn) && vl))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vh vw vl vb : Bool,
    ((!vl) && ((vh && (!vw)) && ((!vl) && vb))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem g_p2_possible : ∃ vn vk vl : Bool,
    ((!vl) && (!((vk && vn) && vl))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vn vk vh vw vl vb : Bool,
    ((!((vk && vn) && vl)) && ((vh && (!vw)) && ((!vl) && vb))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vn vk vh vw vl vb : Bool,
    ((!vl) && (!((vk && vn) && vl)) && ((vh && (!vw)) && ((!vl) && vb))) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

end Philosophy.Tests.Boolean.FalsePromising
