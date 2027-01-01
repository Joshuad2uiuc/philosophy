module

import Init

/-!
# Gödel and Scott · Ontological proof

Which genuinely selective guards transmit contingency?

Two connected worlds each have a chosen God-like witness. G(x) says x is God-like. H(x) is a
candidate guard. The sentence E abbreviates ∃y Q(y). Only truth at the witnesses is tested. An
unselected individual may realize E or distinguish a guard.

## Boolean variables

* `va` — E here
* `vb` — E there
* `vc` — H at this witness
* `vd` — H at that witness
* `vg` — the range admits G(x) and E conjoined
* `vh` — the range admits H(x) and E conjoined
* `vl` — the range admits the bare lift of E
* `vr` — H itself is admitted

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* observation — `a`
* stable — `r → (c ↔ d)`
* lift — `l → (a ↔ b)`
* divine — `g → (a ↔ b)`
* selected — `h → ((c ∧ a) ↔ (d ∧ b))`

Initial goal G — `b`

* P1 (allow) — `((h ∧ r) ∧ ((¬c ∧ ¬d) ∧ (a ∧ ¬b)))`
* P2 (forbid) — `((h ∧ r) ∧ (c ∧ ¬(a ↔ b)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Ontological

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb)))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb)))) && (!vb)) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb)))) && ((vh && vr) && (((!vc) && (!vd)) &&
      (va && (!vb))))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r0_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb)))) && ((vh && vr) && (vc && (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 1. Set the syntax premise to ¬l.

theorem r1_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl)) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl)) && (!vb)) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl)) && ((vh && vr) && (((!vc) &&
      (!vd)) && (va && (!vb))))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r1_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl)) && ((vh && vr) && (vc && (!(va
      == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 2. Set the closure premise to h.

theorem r2_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh) && (!vb)) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh) && ((vh && vr) && (((!vc)
      && (!vd)) && (va && (!vb))))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r2_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh) && ((vh && vr) && (vc &&
      (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 3. Set the vocabulary premise to r.

theorem r3_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr) && (!vb)) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r3_probe1_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr) && ((vh && vr) &&
      (((!vc) && (!vd)) && (va && (!vb))))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r3_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr) && ((vh && vr) &&
      (vc && (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 4. Set the coverage premise to c.

theorem r4_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) = true := by
  exact ⟨true, true, true, true, false, true, false, true, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && (!vb)) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r4_probe1_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && ((vh && vr)
      && (((!vc) && (!vd)) && (va && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r4_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && ((vh && vr)
      && (vc && (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 5. Test the goal (a ↔ b).

theorem r5_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) = true := by
  exact ⟨true, true, true, true, false, true, false, true, by decide⟩

theorem r5_conclusion_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && (!(va ==
      vb))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r5_original_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && (!vb)) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r5_probe1_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && ((vh && vr)
      && (((!vc) && (!vd)) && (va && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r5_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((va && ((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && ((vh && vr)
      && (vc && (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 6. Remove the observation premise.

theorem r6_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) && ((!vh)
      || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) = true := by
  exact ⟨false, false, true, true, false, true, false, true, by decide⟩

theorem r6_conclusion_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && (!(va ==
      vb))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r6_original_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && (!vb)) = true := by
  exact ⟨false, false, true, true, false, true, false, true, by decide⟩

theorem r6_probe1_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && ((vh && vr)
      && (((!vc) && (!vd)) && (va && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r6_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vr && vc) && ((vh && vr)
      && (vc && (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 7. Remove the vocabulary premise.

theorem r7_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) && ((!vh)
      || ((vc && va) == (vd && vb))) && (!vl) && vh && vc) = true := by
  exact ⟨false, false, true, false, false, true, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vc) && (!(va == vb))) = true := by
  exact ⟨false, true, true, false, false, true, false, false, by decide⟩

theorem r7_original_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vc) && (!vb)) = true := by
  exact ⟨false, false, true, false, false, true, false, false, by decide⟩

theorem r7_probe1_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vc) && ((vh && vr) &&
      (((!vc) && (!vd)) && (va && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && vc) && ((vh && vr) &&
      (vc && (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 8. Set the coverage premise to (¬c ∧ ¬d).

theorem r8_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) && ((!vh)
      || ((vc && va) == (vd && vb))) && (!vl) && vh && ((!vc) && (!vd))) = true := by
  exact ⟨false, false, false, false, false, true, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && ((!vc) && (!vd))) &&
      (!(va == vb))) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r8_original_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && ((!vc) && (!vd))) &&
      (!vb)) = true := by
  exact ⟨false, false, false, false, false, true, false, false, by decide⟩

theorem r8_probe1_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && ((!vc) && (!vd))) &&
      ((vh && vr) && (((!vc) && (!vd)) && (va && (!vb))))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r8_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && (!vl) && vh && ((!vc) && (!vd))) &&
      ((vh && vr) && (vc && (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 9. Set the syntax premise to (¬l ∧ g).

theorem r9_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) && ((!vh)
      || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) && (!vd))) = true := by
  exact ⟨false, false, false, false, true, true, false, false, by decide⟩

theorem r9_conclusion_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) &&
      (!vd))) && (!(va == vb))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r9_original_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) &&
      (!vd))) && (!vb)) = true := by
  exact ⟨false, false, false, false, true, true, false, false, by decide⟩

theorem r9_probe1_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) &&
      (!vd))) && ((vh && vr) && (((!vc) && (!vd)) && (va && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) &&
      (!vd))) && ((vh && vr) && (vc && (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 10. Test the goal b.

theorem r10_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) && ((!vh)
      || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) && (!vd))) = true := by
  exact ⟨false, false, false, false, true, true, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) &&
      (!vd))) && (!vb)) = true := by
  exact ⟨false, false, false, false, true, true, false, false, by decide⟩

theorem r10_probe1_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) &&
      (!vd))) && ((vh && vr) && (((!vc) && (!vd)) && (va && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) &&
      (!vd))) && ((vh && vr) && (vc && (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Round 11. Set the source premise to (a ∨ b).

theorem r11_premises_witness : ∃ va vb vc vd vg vh vl vr : Bool,
    (((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) && ((!vh)
      || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) && (!vd)) && (va
      || vb)) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r11_conclusion_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) && (!vd))
      && (va || vb)) && (!vb)) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r11_probe1_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) && (!vd))
      && (va || vb)) && ((vh && vr) && (((!vc) && (!vd)) && (va && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd vg vh vl vr : Bool) :
    ((((!vr) || (vc == vd)) && ((!vl) || (va == vb)) && ((!vg) || (va == vb)) &&
      ((!vh) || ((vc && va) == (vd && vb))) && ((!vl) && vg) && vh && ((!vc) && (!vd))
      && (va || vb)) && ((vh && vr) && (vc && (!(va == vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vl vr; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vb : Bool,
    (vb) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd vh vr : Bool,
    (((vh && vr) && (((!vc) && (!vd)) && (va && (!vb))))) = true := by
  exact ⟨true, false, false, false, true, true, by decide⟩

theorem p2_possible : ∃ va vb vc vh vr : Bool,
    ((!((vh && vr) && (vc && (!(va == vb)))))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vc vd vh vr : Bool) :
    (vb && ((vh && vr) && (((!vc) && (!vd)) && (va && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vh vr; decide +kernel)

theorem g_p2_possible : ∃ va vb vc vh vr : Bool,
    (vb && (!((vh && vr) && (vc && (!(va == vb)))))) = true := by
  exact ⟨false, true, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd vh vr : Bool,
    ((!((vh && vr) && (vc && (!(va == vb))))) && ((vh && vr) && (((!vc) && (!vd)) &&
      (va && (!vb))))) = true := by
  exact ⟨true, false, false, false, true, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vc vd vh vr : Bool) :
    (vb && (!((vh && vr) && (vc && (!(va == vb))))) && ((vh && vr) && (((!vc) &&
      (!vd)) && (va && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vc vd vh vr; decide +kernel)

end Philosophy.Tests.Boolean.Ontological
