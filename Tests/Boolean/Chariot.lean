module

import Init

/-!
# Nāgasena · The chariot and the self

Can records distinguish a repaired chariot from an interpolated one?

Complete assembled endpoints have no common part. Compare a proposed intermediate vehicle
retaining a pole first and an axle second. Transmission means a real causal handoff in the
repair process. Ordinary reports at the endpoints are fixed.

## Boolean variables

* `vp` — first proposed token match
* `vq` — second proposed token match
* `vm` — middle scene occurred
* `va` — first causal handoff
* `vb` — second causal handoff
* `vl` — first record signed
* `vr` — second record signed
* `vt` — certificates independently verified

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* overlap — `(p ∧ q)`
* event — `((a ∨ b) → m)`

Initial goal G — `(a ∧ b)`

* P1 (allow) — `p ∧ q ∧ m ∧ ¬a ∧ ¬b`
* P2 (forbid) — `¬m ∧ (a ∨ b)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Chariot

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vp vq vm va vb : Bool,
    ((vp && vq) && ((!(va || vb)) || vm)) = true := by
  exact ⟨true, true, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vp vq vm va vb : Bool,
    (((vp && vq) && ((!(va || vb)) || vm)) && (!(va && vb))) = true := by
  exact ⟨true, true, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ vp vq vm va vb : Bool,
    (((vp && vq) && ((!(va || vb)) || vm)) && ((((vp && vq) && vm) && (!va)) &&
      (!vb))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem r0_probe2_excluded (vp vq vm va vb : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm)) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb; decide +kernel)

-- Round 1. Set the reality premise to m.

theorem r1_premises_witness : ∃ vp vq vm va vb : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && vm) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vp vq vm va vb : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && vm) && (!(va && vb))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vp vq vm va vb : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && vm) && ((((vp && vq) && vm) && (!va)) &&
      (!vb))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem r1_probe2_excluded (vp vq vm va vb : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && vm) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb; decide +kernel)

-- Round 2. Set the paper premise to (l ∧ r).

theorem r2_premises_witness : ∃ vp vq vm va vb vl vr : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr)) = true := by
  exact ⟨true, true, true, false, false, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ vp vq vm va vb vl vr : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr)) && (!(va && vb))) = true := by
  exact ⟨true, true, true, false, false, true, true, by decide⟩

theorem r2_probe1_witness : ∃ vp vq vm va vb vl vr : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr)) && ((((vp && vq) && vm)
      && (!va)) && (!vb))) = true := by
  exact ⟨true, true, true, false, false, true, true, by decide⟩

theorem r2_probe2_excluded (vp vq vm va vb vl vr : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr)) && ((!vm) && (va ||
      vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr; decide +kernel)

-- Round 3. Set the check premise to (t → ((l → a) ∧ (r → b))).

theorem r3_premises_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      va) && ((!vr) || vb)))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      va) && ((!vr) || vb)))) && (!(va && vb))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r3_probe1_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      va) && ((!vr) || vb)))) && ((((vp && vq) && vm) && (!va)) && (!vb))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r3_probe2_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      va) && ((!vr) || vb)))) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

-- Round 4. Set the seal premise to t.

theorem r4_premises_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      va) && ((!vr) || vb))) && vt) = true := by
  exact ⟨true, true, true, true, true, true, true, true, by decide⟩

theorem r4_conclusion_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      va) && ((!vr) || vb))) && vt) && (!(va && vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

theorem r4_probe1_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      va) && ((!vr) || vb))) && vt) && ((((vp && vq) && vm) && (!va)) && (!vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

theorem r4_probe2_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      va) && ((!vr) || vb))) && vt) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

-- Round 5. Set the check premise to (t → ((l → p) ∧ (r → q))).

theorem r5_premises_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      vp) && ((!vr) || vq))) && vt) = true := by
  exact ⟨true, true, true, false, false, true, true, true, by decide⟩

theorem r5_conclusion_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      vp) && ((!vr) || vq))) && vt) && (!(va && vb))) = true := by
  exact ⟨true, true, true, false, false, true, true, true, by decide⟩

theorem r5_probe1_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      vp) && ((!vr) || vq))) && vt) && ((((vp && vq) && vm) && (!va)) && (!vb))) = true := by
  exact ⟨true, true, true, false, false, true, true, true, by decide⟩

theorem r5_probe2_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && vm && (vl && vr) && ((!vt) || (((!vl) ||
      vp) && ((!vr) || vq))) && vt) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

-- Round 6. Remove the reality premise.

theorem r6_premises_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!vl) || vp) &&
      ((!vr) || vq))) && vt) = true := by
  exact ⟨true, true, false, false, false, true, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!vl) || vp) &&
      ((!vr) || vq))) && vt) && (!(va && vb))) = true := by
  exact ⟨true, true, false, false, false, true, true, true, by decide⟩

theorem r6_probe1_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!vl) || vp) &&
      ((!vr) || vq))) && vt) && ((((vp && vq) && vm) && (!va)) && (!vb))) = true := by
  exact ⟨true, true, true, false, false, true, true, true, by decide⟩

theorem r6_probe2_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!vl) || vp) &&
      ((!vr) || vq))) && vt) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

-- Round 7. Test the goal m.

theorem r7_premises_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!vl) || vp) &&
      ((!vr) || vq))) && vt) = true := by
  exact ⟨true, true, false, false, false, true, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!vl) || vp) &&
      ((!vr) || vq))) && vt) && (!vm)) = true := by
  exact ⟨true, true, false, false, false, true, true, true, by decide⟩

theorem r7_original_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!vl) || vp) &&
      ((!vr) || vq))) && vt) && (!(va && vb))) = true := by
  exact ⟨true, true, false, false, false, true, true, true, by decide⟩

theorem r7_probe1_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!vl) || vp) &&
      ((!vr) || vq))) && vt) && ((((vp && vq) && vm) && (!va)) && (!vb))) = true := by
  exact ⟨true, true, true, false, false, true, true, true, by decide⟩

theorem r7_probe2_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!vl) || vp) &&
      ((!vr) || vq))) && vt) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

-- Round 8. Set the check premise to (t → ((l ∧ p) → a)).

theorem r8_premises_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || ((!(vl && vp)) ||
      va)) && vt) = true := by
  exact ⟨true, true, true, true, false, true, true, true, by decide⟩

theorem r8_conclusion_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || ((!(vl && vp)) ||
      va)) && vt) && (!vm)) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

theorem r8_original_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || ((!(vl && vp)) ||
      va)) && vt) && (!(va && vb))) = true := by
  exact ⟨true, true, true, true, false, true, true, true, by decide⟩

theorem r8_probe1_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || ((!(vl && vp)) ||
      va)) && vt) && ((((vp && vq) && vm) && (!va)) && (!vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

theorem r8_probe2_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || ((!(vl && vp)) ||
      va)) && vt) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

-- Round 9. Test the goal (m ∧ (a ∧ b)).

theorem r9_premises_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || ((!(vl && vp)) ||
      va)) && vt) = true := by
  exact ⟨true, true, true, true, false, true, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || ((!(vl && vp)) ||
      va)) && vt) && (!(vm && (va && vb)))) = true := by
  exact ⟨true, true, true, true, false, true, true, true, by decide⟩

theorem r9_original_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || ((!(vl && vp)) ||
      va)) && vt) && (!(va && vb))) = true := by
  exact ⟨true, true, true, true, false, true, true, true, by decide⟩

theorem r9_probe1_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || ((!(vl && vp)) ||
      va)) && vt) && ((((vp && vq) && vm) && (!va)) && (!vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

theorem r9_probe2_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || ((!(vl && vp)) ||
      va)) && vt) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

-- Round 10. Set the check premise to (t → (((l ∧ p) → a) ∧ ((r ∧ q) → b))).

theorem r10_premises_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp)) ||
      va) && ((!(vr && vq)) || vb))) && vt) = true := by
  exact ⟨true, true, true, true, true, true, true, true, by decide⟩

theorem r10_conclusion_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb))) && vt) && (!(vm && (va && vb)))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

theorem r10_original_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb))) && vt) && (!(va && vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

theorem r10_probe1_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb))) && vt) && ((((vp && vq) && vm) && (!va)) &&
      (!vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

theorem r10_probe2_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb))) && vt) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

-- Round 11. Remove the seal premise.

theorem r11_premises_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp)) ||
      va) && ((!(vr && vq)) || vb)))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb)))) && (!(vm && (va && vb)))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r11_original_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb)))) && (!(va && vb))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r11_probe1_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb)))) && ((((vp && vq) && vm) && (!va)) && (!vb))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r11_probe2_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb)))) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

-- Round 12. Test the goal (t → (m ∧ (a ∧ b))).

theorem r12_premises_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    ((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp)) ||
      va) && ((!(vr && vq)) || vb)))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r12_conclusion_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb)))) && (!((!vt) || (vm && (va && vb))))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

theorem r12_original_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb)))) && (!(va && vb))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r12_probe1_witness : ∃ vp vq vm va vb vl vr vt : Bool,
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb)))) && ((((vp && vq) && vm) && (!va)) && (!vb))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r12_probe2_excluded (vp vq vm va vb vl vr vt : Bool) :
    (((vp && vq) && ((!(va || vb)) || vm) && (vl && vr) && ((!vt) || (((!(vl && vp))
      || va) && ((!(vr && vq)) || vb)))) && ((!vm) && (va || vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb vl vr vt; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb : Bool,
    ((va && vb)) = true := by
  exact ⟨true, true, by decide⟩

theorem p1_for_p1_possible : ∃ vp vq vm va vb : Bool,
    (((((vp && vq) && vm) && (!va)) && (!vb))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem p2_possible : ∃ vm va vb : Bool,
    ((!((!vm) && (va || vb)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vp vq vm va vb : Bool) :
    ((va && vb) && ((((vp && vq) && vm) && (!va)) && (!vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb; decide +kernel)

theorem g_p2_possible : ∃ vm va vb : Bool,
    ((va && vb) && (!((!vm) && (va || vb)))) = true := by
  exact ⟨true, true, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vp vq vm va vb : Bool,
    ((!((!vm) && (va || vb))) && ((((vp && vq) && vm) && (!va)) && (!vb))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vp vq vm va vb : Bool) :
    ((va && vb) && (!((!vm) && (va || vb))) && ((((vp && vq) && vm) && (!va)) &&
      (!vb))) = false := by
  first
  | grind
  | (revert vp vq vm va vb; decide +kernel)

end Philosophy.Tests.Boolean.Chariot
