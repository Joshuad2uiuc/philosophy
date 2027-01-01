module

import Init

/-!
# Fricker · Testimonial injustice

When does a biased discount withhold warranted recognition?

Actual credit is grade one or two. Removing a targeted prejudice gives two or three. Evidence
warrants two or three. Acceptance starts at two and explicit attribution at three.

## Boolean variables

* `va` — actual grade is two
* `vr` — removing prejudice gives three
* `vw` — evidence warrants three
* `vb` — removal raises the grade
* `vt` — acceptance changes after removal
* `vc` — attribution is restored by removal
* `vl` — some warranted response was lost
* `vj` — an independent audit finds a wrong to the speaker in this exchange

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* grade — `b ↔ (¬a ∨ r)`
* acceptance — `t ↔ ¬a`
* credit — `c ↔ r`
* proxy — `l ↔ (t ∨ c)`
* discount — `b`

Initial goal G — `l`

* P1 (allow) — `(a ∧ r) ∧ (w ∧ (l ∧ ¬t))`
* P2 (forbid) — `(a ∧ r) ∧ (¬w ∧ l)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.TestimonialInjustice

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vr vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || vc)) && vb) = true := by
  exact ⟨false, false, true, true, false, true, by decide⟩

theorem r0_conclusion_excluded (va vr vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || vc)) &&
      vb) && (!vl)) = false := by
  first
  | grind
  | (revert va vr vb vt vc vl; decide +kernel)

theorem r0_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || vc)) &&
      vb) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r0_probe2_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || vc)) &&
      vb) && ((va && vr) && ((!vw) && vl))) = true := by
  exact ⟨true, true, false, true, false, true, true, by decide⟩

-- Round 1. Set the proxy premise to l ↔ (t ∨ (c ∧ w)).

theorem r1_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb) && (!vl)) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r1_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r1_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 2. Set the restored premise to c.

theorem r2_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc) && (!vl)) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r2_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r2_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 3. Set the warrant premise to w.

theorem r3_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc && vw) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r3_conclusion_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc && vw) && (!vl)) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

theorem r3_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc && vw) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r3_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc && vw) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 4. Test the goal l → t.

theorem r4_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc && vw) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc && vw) && (!((!vl) || vt))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r4_original_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc && vw) && (!vl)) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

theorem r4_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc && vw) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r4_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vc && vw) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 5. Remove the restored premise.

theorem r5_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw) = true := by
  exact ⟨false, false, true, true, true, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw) && (!((!vl) || vt))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r5_original_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw) && (!vl)) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

theorem r5_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r5_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 6. Set the accepted premise to a.

theorem r6_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw && va) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw && va) && (!((!vl) || vt))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r6_original_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw && va) && (!vl)) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

theorem r6_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw && va) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r6_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw && va) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 7. Test the goal l → j.

theorem r7_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw && va) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ va vr vw vb vt vc vl vj : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw && va) && (!((!vl) || vj))) = true := by
  exact ⟨true, true, true, true, false, true, true, false, by decide⟩

theorem r7_original_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw && va) && (!vl)) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

theorem r7_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw && va) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r7_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && vw && va) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 8. Remove the warrant premise.

theorem r8_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && va) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vr vw vb vt vc vl vj : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && va) && (!((!vl) || vj))) = true := by
  exact ⟨true, true, true, true, false, true, true, false, by decide⟩

theorem r8_original_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && va) && (!vl)) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r8_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && va) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r8_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && va) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 9. Test the goal l ↔ w.

theorem r9_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && va) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r9_conclusion_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && va) && (!(vl == vw))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

theorem r9_original_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && va) && (!vl)) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r9_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && va) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r9_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && vb && va) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 10. Remove the discount premise.

theorem r10_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && va) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && va) && (!(vl == vw))) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r10_original_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && va) && (!vl)) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r10_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && va) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r10_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && va) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 11. Test the goal l ↔ (b ∧ w).

theorem r11_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && va) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r11_conclusion_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && va) && (!(vl == (vb && vw)))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

theorem r11_original_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && va) && (!vl)) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r11_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && va) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r11_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw))) && va) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 12. Remove the accepted premise.

theorem r12_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw)))) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw)))) && (!(vl == (vb && vw)))) = true := by
  exact ⟨false, false, false, true, true, false, true, by decide⟩

theorem r12_original_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw)))) && (!vl)) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r12_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw)))) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r12_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw)))) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Round 13. Test the goal l ↔ (b ∧ (w ∨ ¬a)).

theorem r13_premises_witness : ∃ va vr vw vb vt vc vl : Bool,
    ((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw)))) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r13_conclusion_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw)))) && (!(vl == (vb && (vw || (!va)))))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

theorem r13_original_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw)))) && (!vl)) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r13_probe1_witness : ∃ va vr vw vb vt vc vl : Bool,
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw)))) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r13_probe2_excluded (va vr vw vb vt vc vl : Bool) :
    (((vb == ((!va) || vr)) && (vt == (!va)) && (vc == vr) && (vl == (vt || (vc &&
      vw)))) && ((va && vr) && ((!vw) && vl))) = false := by
  first
  | grind
  | (revert va vr vw vb vt vc vl; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vl : Bool,
    (vl) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ va vr vw vt vl : Bool,
    (((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

theorem p2_possible : ∃ va vr vw vl : Bool,
    ((!((va && vr) && ((!vw) && vl)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vr vw vt vl : Bool,
    (vl && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

theorem g_p2_possible : ∃ va vr vw vl : Bool,
    (vl && (!((va && vr) && ((!vw) && vl)))) = true := by
  exact ⟨false, false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vr vw vt vl : Bool,
    ((!((va && vr) && ((!vw) && vl))) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vr vw vt vl : Bool,
    (vl && (!((va && vr) && ((!vw) && vl))) && ((va && vr) && (vw && (vl && (!vt))))) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

end Philosophy.Tests.Boolean.TestimonialInjustice
