module

import Init

/-!
# Frankfurt · Responsibility without alternatives

Does a lucky expectation of relief make the second cup a robust alternative?

Joe actually declines and is blamed. Two voluntary recognized alternatives are taking coffee or
calling an adviser. Relief refers to this circumstance. The evidence test is a proposed
additional requirement.

## Boolean variables

* `vc` — coffee would relieve blame
* `vp` — Joe expects coffee relief
* `ve` — adequate grounds for coffee expectation
* `va` — call would relieve blame
* `vq` — Joe expects relief by calling
* `vh` — adequate grounds for call expectation
* `vr` — some alternative passes
* `vt` — test of coffee dose supports relief
* `vv` — test is valid for this cup

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* cup — `(c ∧ p)`
* call — `(¬a ∧ q)`
* evaluation — `(r ↔ ((c ∧ p) ∨ (a ∧ q)))`

Initial goal G — `r`

* P1 (allow) — `((c ∧ p) ∧ (¬e ∧ ¬r))`
* P2 (forbid) — `((c ∧ (p ∧ ¬e)) ∧ ((¬a ∧ h) ∧ r))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.AlternativePossibilities

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vc vp va vq vr : Bool,
    ((vc && vp) && ((!va) && vq) && (vr == ((vc && vp) || (va && vq)))) = true := by
  exact ⟨true, true, false, true, true, by decide⟩

theorem r0_conclusion_excluded (vc vp va vq vr : Bool) :
    (((vc && vp) && ((!va) && vq) && (vr == ((vc && vp) || (va && vq)))) && (!vr)) = false := by
  first
  | grind
  | (revert vc vp va vq vr; decide +kernel)

theorem r0_probe1_excluded (vc vp ve va vq vr : Bool) :
    (((vc && vp) && ((!va) && vq) && (vr == ((vc && vp) || (va && vq)))) && ((vc &&
      vp) && ((!ve) && (!vr)))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vr; decide +kernel)

theorem r0_probe2_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && ((!va) && vq) && (vr == ((vc && vp) || (va && vq)))) && ((vc &&
      (vp && (!ve))) && (((!va) && vh) && vr))) = true := by
  exact ⟨true, true, false, false, true, true, true, by decide⟩

-- Round 1. Set the evaluation premise to (r ↔ (((c ∧ p) ∨ (a ∧ q)) ∧ (e ∨ h))).

theorem r1_premises_witness : ∃ vc vp ve va vq vh vr : Bool,
    ((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) || (va && vq)) && (ve ||
      vh)))) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) || (va && vq)) && (ve ||
      vh)))) && (!vr)) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) || (va && vq)) && (ve ||
      vh)))) && ((vc && vp) && ((!ve) && (!vr)))) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r1_probe2_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) || (va && vq)) && (ve ||
      vh)))) && ((vc && (vp && (!ve))) && (((!va) && vh) && vr))) = true := by
  exact ⟨true, true, false, false, true, true, true, by decide⟩

-- Round 2. Set the grounds premise to (¬e ∧ h).

theorem r2_premises_witness : ∃ vc vp ve va vq vh vr : Bool,
    ((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) || (va && vq)) && (ve || vh)))
      && ((!ve) && vh)) = true := by
  exact ⟨true, true, false, false, true, true, true, by decide⟩

theorem r2_conclusion_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) || (va && vq)) && (ve ||
      vh))) && ((!ve) && vh)) && (!vr)) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

theorem r2_probe1_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) || (va && vq)) && (ve ||
      vh))) && ((!ve) && vh)) && ((vc && vp) && ((!ve) && (!vr)))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

theorem r2_probe2_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) || (va && vq)) && (ve ||
      vh))) && ((!ve) && vh)) && ((vc && (vp && (!ve))) && (((!va) && vh) && vr))) = true := by
  exact ⟨true, true, false, false, true, true, true, by decide⟩

-- Round 3. Set the evaluation premise to (r ↔ (((c ∧ p) ∧ e) ∨ ((a ∧ q) ∧ h))).

theorem r3_premises_witness : ∃ vc vp ve va vq vh vr : Bool,
    ((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) = true := by
  exact ⟨true, true, false, false, true, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && (!vr)) = true := by
  exact ⟨true, true, false, false, true, true, false, by decide⟩

theorem r3_probe1_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && ((vc && vp) && ((!ve) && (!vr)))) = true := by
  exact ⟨true, true, false, false, true, true, false, by decide⟩

theorem r3_probe2_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && ((vc && (vp && (!ve))) && (((!va) && vh) && vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

-- Round 4. Test the goal ¬r.

theorem r4_premises_witness : ∃ vc vp ve va vq vh vr : Bool,
    ((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) = true := by
  exact ⟨true, true, false, false, true, true, false, by decide⟩

theorem r4_conclusion_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && (!(!vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

theorem r4_original_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && (!vr)) = true := by
  exact ⟨true, true, false, false, true, true, false, by decide⟩

theorem r4_probe1_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && ((vc && vp) && ((!ve) && (!vr)))) = true := by
  exact ⟨true, true, false, false, true, true, false, by decide⟩

theorem r4_probe2_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && ((!va) && vq) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && ((vc && (vp && (!ve))) && (((!va) && vh) && vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

-- Round 5. Set the call premise to (a ∧ q).

theorem r5_premises_witness : ∃ vc vp ve va vq vh vr : Bool,
    ((vc && vp) && (va && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) &&
      ((!ve) && vh)) = true := by
  exact ⟨true, true, false, true, true, true, true, by decide⟩

theorem r5_conclusion_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && (va && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) && (!(!vr))) = true := by
  exact ⟨true, true, false, true, true, true, true, by decide⟩

theorem r5_original_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && (va && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) && (!vr)) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

theorem r5_probe1_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && (va && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) && ((vc && vp) && ((!ve) && (!vr)))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

theorem r5_probe2_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && (va && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) && ((vc && (vp && (!ve))) && (((!va) && vh) && vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

-- Round 6. Test the goal (r ∧ ¬e).

theorem r6_premises_witness : ∃ vc vp ve va vq vh vr : Bool,
    ((vc && vp) && (va && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) &&
      ((!ve) && vh)) = true := by
  exact ⟨true, true, false, true, true, true, true, by decide⟩

theorem r6_conclusion_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && (va && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) && (!(vr && (!ve)))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

theorem r6_original_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && (va && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) && (!vr)) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

theorem r6_probe1_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && (va && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) && ((vc && vp) && ((!ve) && (!vr)))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

theorem r6_probe2_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && (va && vq) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) && ((vc && (vp && (!ve))) && (((!va) && vh) && vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

-- Round 7. Set the call premise to (a ∧ ¬q).

theorem r7_premises_witness : ∃ vc vp ve va vq vh vr : Bool,
    ((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && ((!ve) && vh)) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && (!(vr && (!ve)))) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r7_original_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && (!vr)) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r7_probe1_witness : ∃ vc vp ve va vq vh vr : Bool,
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && ((vc && vp) && ((!ve) && (!vr)))) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r7_probe2_excluded (vc vp ve va vq vh vr : Bool) :
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && ((!ve) && vh)) && ((vc && (vp && (!ve))) && (((!va) && vh) && vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr; decide +kernel)

-- Round 8. Set the grounds premise to (e ↔ (t ∧ v)).

theorem r8_premises_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    ((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && (ve == (vt && vv))) = true := by
  exact ⟨true, true, false, true, false, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv))) && (!(vr && (!ve)))) = true := by
  exact ⟨true, true, false, true, false, false, false, false, false, by decide⟩

theorem r8_original_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv))) && (!vr)) = true := by
  exact ⟨true, true, false, true, false, false, false, false, false, by decide⟩

theorem r8_probe1_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv))) && ((vc && vp) && ((!ve) && (!vr)))) = true := by
  exact ⟨true, true, false, true, false, false, false, false, false, by decide⟩

theorem r8_probe2_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv))) && ((vc && (vp && (!ve))) && (((!va) && vh) &&
      vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

-- Round 9. Test the goal r.

theorem r9_premises_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    ((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && (ve == (vt && vv))) = true := by
  exact ⟨true, true, false, true, false, false, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv))) && (!vr)) = true := by
  exact ⟨true, true, false, true, false, false, false, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv))) && ((vc && vp) && ((!ve) && (!vr)))) = true := by
  exact ⟨true, true, false, true, false, false, false, false, false, by decide⟩

theorem r9_probe2_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv))) && ((vc && (vp && (!ve))) && (((!va) && vh) &&
      vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

-- Round 10. Set the assay premise to t.

theorem r10_premises_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    ((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && (ve == (vt && vv)) && vt) = true := by
  exact ⟨true, true, false, true, false, false, false, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv)) && vt) && (!vr)) = true := by
  exact ⟨true, true, false, true, false, false, false, true, false, by decide⟩

theorem r10_probe1_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv)) && vt) && ((vc && vp) && ((!ve) && (!vr)))) = true := by
  exact ⟨true, true, false, true, false, false, false, true, false, by decide⟩

theorem r10_probe2_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv)) && vt) && ((vc && (vp && (!ve))) && (((!va) && vh)
      && vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

-- Round 11. Set the match premise to v.

theorem r11_premises_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    ((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh)))
      && (ve == (vt && vv)) && vt && vv) = true := by
  exact ⟨true, true, true, true, false, false, true, true, true, by decide⟩

theorem r11_conclusion_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv)) && vt && vv) && (!vr)) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

theorem r11_probe1_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv)) && vt && vv) && ((vc && vp) && ((!ve) && (!vr)))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

theorem r11_probe2_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    (((vc && vp) && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) &&
      vh))) && (ve == (vt && vv)) && vt && vv) && ((vc && (vp && (!ve))) && (((!va) &&
      vh) && vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

-- Round 12. Set the cup premise to p.

theorem r12_premises_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    (vp && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) && (ve
      == (vt && vv)) && vt && vv) = true := by
  exact ⟨false, true, true, true, false, false, false, true, true, by decide⟩

theorem r12_conclusion_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    ((vp && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) && (ve
      == (vt && vv)) && vt && vv) && (!vr)) = true := by
  exact ⟨false, true, true, true, false, false, false, true, true, by decide⟩

theorem r12_probe1_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    ((vp && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) && (ve
      == (vt && vv)) && vt && vv) && ((vc && vp) && ((!ve) && (!vr)))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

theorem r12_probe2_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    ((vp && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) && (ve
      == (vt && vv)) && vt && vv) && ((vc && (vp && (!ve))) && (((!va) && vh) && vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

-- Round 13. Test the goal (r ↔ c).

theorem r13_premises_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    (vp && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) && (ve
      == (vt && vv)) && vt && vv) = true := by
  exact ⟨false, true, true, true, false, false, false, true, true, by decide⟩

theorem r13_conclusion_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    ((vp && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) && (ve
      == (vt && vv)) && vt && vv) && (!(vr == vc))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

theorem r13_original_witness : ∃ vc vp ve va vq vh vr vt vv : Bool,
    ((vp && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) && (ve
      == (vt && vv)) && vt && vv) && (!vr)) = true := by
  exact ⟨false, true, true, true, false, false, false, true, true, by decide⟩

theorem r13_probe1_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    ((vp && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) && (ve
      == (vt && vv)) && vt && vv) && ((vc && vp) && ((!ve) && (!vr)))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

theorem r13_probe2_excluded (vc vp ve va vq vh vr vt vv : Bool) :
    ((vp && (va && (!vq)) && (vr == (((vc && vp) && ve) || ((va && vq) && vh))) && (ve
      == (vt && vv)) && vt && vv) && ((vc && (vp && (!ve))) && (((!va) && vh) && vr))) = false := by
  first
  | grind
  | (revert vc vp ve va vq vh vr vt vv; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vr : Bool,
    (vr) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vc vp ve vr : Bool,
    (((vc && vp) && ((!ve) && (!vr)))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem p2_possible : ∃ vc vp ve va vh vr : Bool,
    ((!((vc && (vp && (!ve))) && (((!va) && vh) && vr)))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vc vp ve vr : Bool) :
    (vr && ((vc && vp) && ((!ve) && (!vr)))) = false := by
  first
  | grind
  | (revert vc vp ve vr; decide +kernel)

theorem g_p2_possible : ∃ vc vp ve va vh vr : Bool,
    (vr && (!((vc && (vp && (!ve))) && (((!va) && vh) && vr)))) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vc vp ve va vh vr : Bool,
    ((!((vc && (vp && (!ve))) && (((!va) && vh) && vr))) && ((vc && vp) && ((!ve) &&
      (!vr)))) = true := by
  exact ⟨true, true, false, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vc vp ve va vh vr : Bool) :
    (vr && (!((vc && (vp && (!ve))) && (((!va) && vh) && vr))) && ((vc && vp) &&
      ((!ve) && (!vr)))) = false := by
  first
  | grind
  | (revert vc vp ve va vh vr; decide +kernel)

end Philosophy.Tests.Boolean.AlternativePossibilities
