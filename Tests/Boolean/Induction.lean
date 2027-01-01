module

import Init

/-!
# Hume · Induction

Can a loaf assay distinguish a warranted failure from a lucky label?

Two loaves nourished. A positive marker is now recorded. A comparison pair under comparable
conditions tests the same marker on one nourishing and one failing loaf. This is a diagnostic
comparison only.

## Boolean variables

* `va` — marker is a composition assay rather than color
* `vp` — marker positive on nourishing control
* `vq` — marker positive on failing control
* `vi` — controls independent of training history
* `vv` — agent sees evidence
* `vw` — material license granted
* `vj` — agent justified
* `vn` — next loaf nourishes
* `vt` — following loaf nourishes

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* historical — `p`
* rule — `w ↔ p`
* uptake — `j ↔ (w ∧ v)`

Initial goal G — `j`

* P1 (forbid) — `((¬a ∧ q) ∧ w)`
* P2 (allow) — `((a ∧ (p ∧ ¬q)) ∧ ((i ∧ (v ∧ w)) ∧ (j ∧ ¬n)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Induction

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vp vv vw vj : Bool,
    (vp && (vw == vp) && (vj == (vw && vv))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem r0_conclusion_witness : ∃ vp vv vw vj : Bool,
    ((vp && (vw == vp) && (vj == (vw && vv))) && (!vj)) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem r0_probe1_witness : ∃ va vp vq vv vw vj : Bool,
    ((vp && (vw == vp) && (vj == (vw && vv))) && (((!va) && vq) && vw)) = true := by
  exact ⟨false, true, true, false, true, false, by decide⟩

theorem r0_probe2_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    ((vp && (vw == vp) && (vj == (vw && vv))) && ((va && (vp && (!vq))) && ((vi && (vv
      && vw)) && (vj && (!vn))))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

-- Round 1. Set the view premise to v.

theorem r1_premises_witness : ∃ vp vv vw vj : Bool,
    (vp && (vw == vp) && (vj == (vw && vv)) && vv) = true := by
  exact ⟨true, true, true, true, by decide⟩

theorem r1_conclusion_excluded (vp vv vw vj : Bool) :
    ((vp && (vw == vp) && (vj == (vw && vv)) && vv) && (!vj)) = false := by
  first
  | grind
  | (revert vp vv vw vj; decide +kernel)

theorem r1_probe1_witness : ∃ va vp vq vv vw vj : Bool,
    ((vp && (vw == vp) && (vj == (vw && vv)) && vv) && (((!va) && vq) && vw)) = true := by
  exact ⟨false, true, true, true, true, true, by decide⟩

theorem r1_probe2_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    ((vp && (vw == vp) && (vj == (vw && vv)) && vv) && ((va && (vp && (!vq))) && ((vi
      && (vv && vw)) && (vj && (!vn))))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

-- Round 2. Set the label premise to ¬a.

theorem r2_premises_witness : ∃ va vp vv vw vj : Bool,
    (vp && (vw == vp) && (vj == (vw && vv)) && vv && (!va)) = true := by
  exact ⟨false, true, true, true, true, by decide⟩

theorem r2_conclusion_excluded (va vp vv vw vj : Bool) :
    ((vp && (vw == vp) && (vj == (vw && vv)) && vv && (!va)) && (!vj)) = false := by
  first
  | grind
  | (revert va vp vv vw vj; decide +kernel)

theorem r2_probe1_witness : ∃ va vp vq vv vw vj : Bool,
    ((vp && (vw == vp) && (vj == (vw && vv)) && vv && (!va)) && (((!va) && vq) && vw)) = true := by
  exact ⟨false, true, true, true, true, true, by decide⟩

theorem r2_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == vp) && (vj == (vw && vv)) && vv && (!va)) && ((va && (vp && (!vq)))
      && ((vi && (vv && vw)) && (vj && (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Round 3. Set the negative premise to q.

theorem r3_premises_witness : ∃ va vp vq vv vw vj : Bool,
    (vp && (vw == vp) && (vj == (vw && vv)) && vv && (!va) && vq) = true := by
  exact ⟨false, true, true, true, true, true, by decide⟩

theorem r3_conclusion_excluded (va vp vq vv vw vj : Bool) :
    ((vp && (vw == vp) && (vj == (vw && vv)) && vv && (!va) && vq) && (!vj)) = false := by
  first
  | grind
  | (revert va vp vq vv vw vj; decide +kernel)

theorem r3_probe1_witness : ∃ va vp vq vv vw vj : Bool,
    ((vp && (vw == vp) && (vj == (vw && vv)) && vv && (!va) && vq) && (((!va) && vq)
      && vw)) = true := by
  exact ⟨false, true, true, true, true, true, by decide⟩

theorem r3_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == vp) && (vj == (vw && vv)) && vv && (!va) && vq) && ((va && (vp &&
      (!vq))) && ((vi && (vv && vw)) && (vj && (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Round 4. Set the rule premise to w ↔ ((p ∧ ¬q) ∧ i).

theorem r4_premises_witness : ∃ va vp vq vi vv vw vj : Bool,
    (vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) && vq) = true := by
  exact ⟨false, true, true, false, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vp vq vi vv vw vj : Bool,
    ((vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) && vq)
      && (!vj)) = true := by
  exact ⟨false, true, true, false, true, false, false, by decide⟩

theorem r4_probe1_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) && vq)
      && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r4_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) && vq)
      && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj && (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Round 5. Set the negative premise to ¬q.

theorem r5_premises_witness : ∃ va vp vq vi vv vw vj : Bool,
    (vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) &&
      (!vq)) = true := by
  exact ⟨false, true, false, false, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vp vq vi vv vw vj : Bool,
    ((vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) &&
      (!vq)) && (!vj)) = true := by
  exact ⟨false, true, false, false, true, false, false, by decide⟩

theorem r5_probe1_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) &&
      (!vq)) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r5_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) &&
      (!vq)) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj && (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Round 6. Set the provenance premise to i.

theorem r6_premises_witness : ∃ va vp vq vi vv vw vj : Bool,
    (vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) && (!vq)
      && vi) = true := by
  exact ⟨false, true, false, true, true, true, true, by decide⟩

theorem r6_conclusion_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) &&
      (!vq) && vi) && (!vj)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r6_probe1_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) &&
      (!vq) && vi) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r6_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == ((vp && (!vq)) && vi)) && (vj == (vw && vv)) && vv && (!va) &&
      (!vq) && vi) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Round 7. Set the rule premise to w ↔ (((p ∧ ¬q) ∧ i) ∧ a).

theorem r7_premises_witness : ∃ va vp vq vi vv vw vj : Bool,
    (vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && (!va)
      && (!vq) && vi) = true := by
  exact ⟨false, true, false, true, true, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vp vq vi vv vw vj : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && (!va)
      && (!vq) && vi) && (!vj)) = true := by
  exact ⟨false, true, false, true, true, false, false, by decide⟩

theorem r7_probe1_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && (!va)
      && (!vq) && vi) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r7_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && (!va)
      && (!vq) && vi) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Round 8. Set the label premise to a.

theorem r8_premises_witness : ∃ va vp vq vi vv vw vj : Bool,
    (vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi) = true := by
  exact ⟨true, true, false, true, true, true, true, by decide⟩

theorem r8_conclusion_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi) && (!vj)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r8_probe1_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r8_probe2_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

-- Round 9. Set the view premise to ¬v.

theorem r9_premises_witness : ∃ va vp vq vi vv vw vj : Bool,
    (vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vp vq vi vv vw vj : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && (!vj)) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r9_probe1_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r9_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Round 10. Test the goal w.

theorem r10_premises_witness : ∃ va vp vq vi vv vw vj : Bool,
    (vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r10_conclusion_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && (!vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r10_original_witness : ∃ va vp vq vi vv vw vj : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && (!vj)) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r10_probe1_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r10_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Round 11. Test the goal (w ∧ n).

theorem r11_premises_witness : ∃ va vp vq vi vv vw vj : Bool,
    (vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && (!(vw && vn))) = true := by
  exact ⟨true, true, false, true, false, true, false, false, by decide⟩

theorem r11_original_witness : ∃ va vp vq vi vv vw vj : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && (!vj)) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r11_probe1_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r11_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && (!vv) && va
      && (!vq) && vi) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Round 12. Set the view premise to v.

theorem r12_premises_witness : ∃ va vp vq vi vv vw vj : Bool,
    (vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi) = true := by
  exact ⟨true, true, false, true, true, true, true, by decide⟩

theorem r12_conclusion_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi) && (!(vw && vn))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem r12_original_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi) && (!vj)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r12_probe1_excluded (va vp vq vi vv vw vj : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj; decide +kernel)

theorem r12_probe2_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

-- Round 13. Set the result premise to ¬n.

theorem r13_premises_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    (vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && (!vn)) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem r13_conclusion_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && (!vn)) && (!(vw && vn))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem r13_original_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && (!vn)) && (!vj)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

theorem r13_probe1_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && (!vn)) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

theorem r13_probe2_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && (!vn)) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

-- Round 14. Test the goal (j ∧ w).

theorem r14_premises_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    (vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && (!vn)) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem r14_conclusion_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && (!vn)) && (!(vj && vw))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

theorem r14_original_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && (!vn)) && (!vj)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

theorem r14_probe1_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && (!vn)) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

theorem r14_probe2_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && (!vn)) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

-- Round 15. Set the result premise to n.

theorem r15_premises_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    (vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && vn) = true := by
  exact ⟨true, true, false, true, true, true, true, true, by decide⟩

theorem r15_conclusion_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && vn) && (!(vj && vw))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

theorem r15_original_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && vn) && (!vj)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

theorem r15_probe1_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && vn) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

theorem r15_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && vn) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Round 16. Test the goal (j ∧ t).

theorem r16_premises_witness : ∃ va vp vq vi vv vw vj vn : Bool,
    (vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && vn) = true := by
  exact ⟨true, true, false, true, true, true, true, true, by decide⟩

theorem r16_conclusion_witness : ∃ va vp vq vi vv vw vj vn vt : Bool,
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && vn) && (!(vj && vt))) = true := by
  exact ⟨true, true, false, true, true, true, true, true, false, by decide⟩

theorem r16_original_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && vn) && (!vj)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

theorem r16_probe1_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && vn) && (((!va) && vq) && vw)) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

theorem r16_probe2_excluded (va vp vq vi vv vw vj vn : Bool) :
    ((vp && (vw == (((vp && (!vq)) && vi) && va)) && (vj == (vw && vv)) && vv && va &&
      (!vq) && vi && vn) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj &&
      (!vn))))) = false := by
  first
  | grind
  | (revert va vp vq vi vv vw vj vn; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vj : Bool,
    (vj) = true := by
  exact ⟨true, by decide⟩

theorem p1_possible : ∃ va vq vw : Bool,
    ((!(((!va) && vq) && vw))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p2_for_p2_possible : ∃ va vp vq vi vv vw vj vn : Bool,
    (((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj && (!vn))))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem g_p1_possible : ∃ va vq vw vj : Bool,
    (vj && (!(((!va) && vq) && vw))) = true := by
  exact ⟨false, false, false, true, by decide⟩

theorem g_p2_for_p2_possible : ∃ va vp vq vi vv vw vj vn : Bool,
    (vj && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj && (!vn))))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem p1_p2_for_p2_possible : ∃ va vp vq vi vv vw vj vn : Bool,
    ((!(((!va) && vq) && vw)) && ((va && (vp && (!vq))) && ((vi && (vv && vw)) && (vj
      && (!vn))))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem g_p1_p2_for_p2_possible : ∃ va vp vq vi vv vw vj vn : Bool,
    (vj && (!(((!va) && vq) && vw)) && ((va && (vp && (!vq))) && ((vi && (vv && vw))
      && (vj && (!vn))))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

end Philosophy.Tests.Boolean.Induction
