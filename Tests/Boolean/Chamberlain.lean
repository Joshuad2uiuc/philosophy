module

import Init

/-!
# Nozick · Wilt Chamberlain

Can a third account relay the refused quarter?

Balances are fan 2, intermediary 1 or 3, Wilt 2 or 3. Reserve 1 and ceiling 3. Consent depends
on the immediate payer alone. Test a direct gift or the two relay orders, allowing an advance
only where specified.

## Boolean variables

* `vd` — Wilt consents to a direct payment
* `vi` — fan and intermediary consent to their leg
* `vj` — intermediary and Wilt consent to their leg
* `vh` — intermediary starts at three
* `vc` — Wilt starts at three
* `va` — an advance before reimbursement is permitted
* `vf` — receive then forward is licensed
* `vb` — advance then replenish is licensed
* `vr` — the net shift to Wilt is reachable

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* direct — `¬d`
* inbound — `i`
* outbound — `j`
* order — `¬a`
* forward — `f ↔ (i ∧ (j ∧ ¬h))`
* advance — `b ↔ (a ∧ (h ∧ (i ∧ j)))`
* paths — `r ↔ ((d ∧ ¬c) ∨ (f ∨ b))`

Initial goal G — `r`

* P1 (allow) — `(¬d ∧ i) ∧ (j ∧ (¬c ∧ r))`
* P2 (forbid) — `c ∧ r`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Chamberlain

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && vj && (!va) && (vf == (vi && (vj && (!vh)))) && (vb == (va && (vh
      && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) = true := by
  exact ⟨false, true, true, true, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && (!vh)))) && (vb == (va && (vh
      && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (!vr)) = true := by
  exact ⟨false, true, true, true, false, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && (!vh)))) && (vb == (va && (vh
      && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (((!vd) && vi) &&
      (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, false, true, false, true, by decide⟩

theorem r0_probe2_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && (!vh)))) && (vb == (va && (vh
      && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (vc && vr)) = true := by
  exact ⟨false, true, true, false, true, false, true, false, true, by decide⟩

-- Round 1. Set the room premise to ¬h.

theorem r1_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && vj && (!va) && (vf == (vi && (vj && (!vh)))) && (vb == (va && (vh
      && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh)) = true := by
  exact ⟨false, true, true, false, false, false, true, false, true, by decide⟩

theorem r1_conclusion_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && (!vh)))) && (vb == (va && (vh
      && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh)) && (!vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

theorem r1_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && (!vh)))) && (vb == (va && (vh
      && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh)) && (((!vd)
      && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, false, true, false, true, by decide⟩

theorem r1_probe2_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && (!vh)))) && (vb == (va && (vh
      && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh)) && (vc &&
      vr)) = true := by
  exact ⟨false, true, true, false, true, false, true, false, true, by decide⟩

-- Round 2. Set the forward premise to f ↔ (i ∧ (j ∧ (¬h ∧ ¬c))).

theorem r2_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh)) = true := by
  exact ⟨false, true, true, false, true, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh))
      && (!vr)) = true := by
  exact ⟨false, true, true, false, true, false, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh))
      && (((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, false, true, false, true, by decide⟩

theorem r2_probe2_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh))
      && (vc && vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

-- Round 3. Set the recipient premise to ¬c.

theorem r3_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh) &&
      (!vc)) = true := by
  exact ⟨false, true, true, false, false, false, true, false, true, by decide⟩

theorem r3_conclusion_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh) &&
      (!vc)) && (!vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

theorem r3_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh) &&
      (!vc)) && (((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, false, true, false, true, by decide⟩

theorem r3_probe2_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vh) &&
      (!vc)) && (vc && vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

-- Round 4. Remove the room premise.

theorem r4_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vc)) = true := by
  exact ⟨false, true, true, true, false, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vc))
      && (!vr)) = true := by
  exact ⟨false, true, true, true, false, false, false, false, false, by decide⟩

theorem r4_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vc))
      && (((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, false, true, false, true, by decide⟩

theorem r4_probe2_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && vj && (!va) && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vc))
      && (vc && vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

-- Round 5. Set the order premise to a.

theorem r5_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va
      && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vc)) = true := by
  exact ⟨false, true, true, false, false, true, true, false, true, by decide⟩

theorem r5_conclusion_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vc))
      && (!vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

theorem r5_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vc))
      && (((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, true, by decide⟩

theorem r5_probe2_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb))) && (!vc))
      && (vc && vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

-- Round 6. Remove the recipient premise.

theorem r6_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va
      && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) = true := by
  exact ⟨false, true, true, false, true, true, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (!vr)) = true := by
  exact ⟨false, true, true, false, true, true, false, false, false, by decide⟩

theorem r6_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (((!vd)
      && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, true, by decide⟩

theorem r6_probe2_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (vc &&
      vr)) = true := by
  exact ⟨false, true, true, true, true, true, false, true, true, by decide⟩

-- Round 7. Test the goal r → ¬c.

theorem r7_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va
      && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) = true := by
  exact ⟨false, true, true, false, true, true, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) &&
      (!((!vr) || (!vc)))) = true := by
  exact ⟨false, true, true, true, true, true, false, true, true, by decide⟩

theorem r7_original_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (!vr)) = true := by
  exact ⟨false, true, true, false, true, true, false, false, false, by decide⟩

theorem r7_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (((!vd)
      && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, true, by decide⟩

theorem r7_probe2_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && vj)))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (vc &&
      vr)) = true := by
  exact ⟨false, true, true, true, true, true, false, true, true, by decide⟩

-- Round 8. Set the advance premise to b ↔ (a ∧ (h ∧ (i ∧ (j ∧ ¬c)))).

theorem r8_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va
      && (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) = true := by
  exact ⟨false, true, true, false, true, true, false, false, false, by decide⟩

theorem r8_conclusion_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb))))
      && (!((!vr) || (!vc)))) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

theorem r8_original_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb))))
      && (!vr)) = true := by
  exact ⟨false, true, true, false, true, true, false, false, false, by decide⟩

theorem r8_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb))))
      && (((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, true, by decide⟩

theorem r8_probe2_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && vj && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb ==
      (va && (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb))))
      && (vc && vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

-- Round 9. Remove the outbound premise.

theorem r9_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va &&
      (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) = true := by
  exact ⟨false, true, false, false, false, true, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va &&
      (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) &&
      (!((!vr) || (!vc)))) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

theorem r9_original_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va &&
      (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) &&
      (!vr)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va &&
      (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) &&
      (((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, true, by decide⟩

theorem r9_probe2_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va &&
      (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (vc
      && vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

-- Round 10. Test the goal ¬c → r.

theorem r10_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((!vd) && vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va &&
      (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) = true := by
  exact ⟨false, true, false, false, false, true, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va &&
      (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) &&
      (!((!(!vc)) || vr))) = true := by
  exact ⟨false, true, false, false, false, true, false, false, false, by decide⟩

theorem r10_original_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va &&
      (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) &&
      (!vr)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (((!vd) && vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va &&
      (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) &&
      (((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, true, by decide⟩

theorem r10_probe2_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    (((!vd) && vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va &&
      (vh && (vi && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (vc
      && vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

-- Round 11. Remove the direct premise.

theorem r11_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi
      && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) = true := by
  exact ⟨false, true, false, false, false, true, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi
      && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (!((!(!vc)) ||
      vr))) = true := by
  exact ⟨false, true, false, false, false, true, false, false, false, by decide⟩

theorem r11_original_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi
      && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (!vr)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, false, by decide⟩

theorem r11_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi
      && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (((!vd) && vi)
      && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, true, by decide⟩

theorem r11_probe2_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    ((vi && va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi
      && (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (vc && vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

-- Round 12. Remove the inbound premise.

theorem r12_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi && (vj
      && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) = true := by
  exact ⟨false, false, false, false, false, true, false, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi &&
      (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (!((!(!vc)) ||
      vr))) = true := by
  exact ⟨false, false, false, false, false, true, false, false, false, by decide⟩

theorem r12_original_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi &&
      (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (!vr)) = true := by
  exact ⟨false, false, false, false, false, true, false, false, false, by decide⟩

theorem r12_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi &&
      (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (((!vd) && vi) &&
      (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, true, by decide⟩

theorem r12_probe2_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    ((va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi &&
      (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (vc && vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

-- Round 13. Test the goal r ↔ (¬c ∧ (d ∨ (i ∧ j))).

theorem r13_premises_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    (va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi && (vj
      && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) = true := by
  exact ⟨false, false, false, false, false, true, false, false, false, by decide⟩

theorem r13_conclusion_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    ((va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi &&
      (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (!(vr == ((!vc)
      && (vd || (vi && vj)))))) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

theorem r13_original_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi &&
      (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (!vr)) = true := by
  exact ⟨false, false, false, false, false, true, false, false, false, by decide⟩

theorem r13_probe1_witness : ∃ vd vi vj vh vc va vf vb vr : Bool,
    ((va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi &&
      (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (((!vd) && vi) &&
      (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, true, by decide⟩

theorem r13_probe2_excluded (vd vi vj vh vc va vf vb vr : Bool) :
    ((va && (vf == (vi && (vj && ((!vh) && (!vc))))) && (vb == (va && (vh && (vi &&
      (vj && (!vc)))))) && (vr == ((vd && (!vc)) || (vf || vb)))) && (vc && vr)) = false := by
  first
  | grind
  | (revert vd vi vj vh vc va vf vb vr; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vr : Bool,
    (vr) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vd vi vj vc vr : Bool,
    ((((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, true, by decide⟩

theorem p2_possible : ∃ vc vr : Bool,
    ((!(vc && vr))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vd vi vj vc vr : Bool,
    (vr && (((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, true, by decide⟩

theorem g_p2_possible : ∃ vc vr : Bool,
    (vr && (!(vc && vr))) = true := by
  exact ⟨false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vd vi vj vc vr : Bool,
    ((!(vc && vr)) && (((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vd vi vj vc vr : Bool,
    (vr && (!(vc && vr)) && (((!vd) && vi) && (vj && ((!vc) && vr)))) = true := by
  exact ⟨false, true, true, false, true, by decide⟩

end Philosophy.Tests.Boolean.Chamberlain
