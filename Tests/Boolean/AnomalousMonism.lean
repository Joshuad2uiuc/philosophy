module

import Init

/-!
# Davidson · Anomalous monism

If the same law covers two decisions, which one can physics identify?

Decisions A and B have distinct mental descriptions and each causes a distinct physical
movement. Both satisfy a common nonmental activation predicate. The candidate law says every
activation causes a movement. Its physical standing and the availability of finer descriptions
are left open. This tests the two decisions only.

## Boolean variables

* `vp` — activation predicate physical
* `vb` — activation predicate biological
* `vr` — physical marker distinguishes A within activations
* `vs` — physical marker distinguishes B within activations
* `vx` — A uniquely physically describable
* `vy` — B uniquely physically describable
* `vf` — physical cause available for each movement
* `vu` — each movement has a unique cause

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* terms — `p ∨ b`
* refinement — `((p ∧ r) → x) ∧ ((p ∧ s) → y)`
* witness — `(u ∧ f) → (x ∧ y)`
* scope — `(x ∧ y) → f`

Initial goal G — `x ∨ y`

* P1 (allow) — `((b ∧ ¬p) ∧ f) ∧ (¬x ∧ ¬y)`
* P2 (forbid) — `(p ∧ r) ∧ ¬x`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.AnomalousMonism

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf)) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf)) && (!(vx || vy))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf)) && (((vb && (!vp)) && vf) && ((!vx) &&
      (!vy)))) = true := by
  exact ⟨false, true, false, false, false, false, true, false, by decide⟩

theorem r0_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf)) && ((vp && vr) && (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 1. Set the closure premise to f.

theorem r1_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf) = true := by
  exact ⟨true, false, false, false, false, false, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf) && (!(vx || vy))) = true := by
  exact ⟨true, false, false, false, false, false, true, false, by decide⟩

theorem r1_probe1_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf) && (((vb && (!vp)) && vf) &&
      ((!vx) && (!vy)))) = true := by
  exact ⟨false, true, false, false, false, false, true, false, by decide⟩

theorem r1_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf) && ((vp && vr) && (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 2. Set the vocabulary premise to b ∧ ¬p.

theorem r2_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp))) = true := by
  exact ⟨false, true, false, false, false, false, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp))) && (!(vx ||
      vy))) = true := by
  exact ⟨false, true, false, false, false, false, true, false, by decide⟩

theorem r2_probe1_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp))) && (((vb &&
      (!vp)) && vf) && ((!vx) && (!vy)))) = true := by
  exact ⟨false, true, false, false, false, false, true, false, by decide⟩

theorem r2_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp))) && ((vp && vr)
      && (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 3. Set the unique premise to u.

theorem r3_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp)) && vu) = true := by
  exact ⟨false, true, false, false, true, true, true, true, by decide⟩

theorem r3_conclusion_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp)) && vu) && (!(vx
      || vy))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r3_probe1_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp)) && vu) && (((vb
      && (!vp)) && vf) && ((!vx) && (!vy)))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r3_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp)) && vu) && ((vp &&
      vr) && (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 4. Test the goal x ∧ y.

theorem r4_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp)) && vu) = true := by
  exact ⟨false, true, false, false, true, true, true, true, by decide⟩

theorem r4_conclusion_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp)) && vu) && (!(vx
      && vy))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r4_original_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp)) && vu) && (!(vx
      || vy))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r4_probe1_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp)) && vu) && (((vb
      && (!vp)) && vf) && ((!vx) && (!vy)))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r4_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp)) && vu) && ((vp &&
      vr) && (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 5. Remove the unique premise.

theorem r5_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp))) = true := by
  exact ⟨false, true, false, false, false, false, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp))) && (!(vx &&
      vy))) = true := by
  exact ⟨false, true, false, false, false, false, true, false, by decide⟩

theorem r5_original_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp))) && (!(vx ||
      vy))) = true := by
  exact ⟨false, true, false, false, false, false, true, false, by decide⟩

theorem r5_probe1_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp))) && (((vb &&
      (!vp)) && vf) && ((!vx) && (!vy)))) = true := by
  exact ⟨false, true, false, false, false, false, true, false, by decide⟩

theorem r5_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vb && (!vp))) && ((vp && vr)
      && (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 6. Set the vocabulary premise to p ∧ b.

theorem r6_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb)) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r6_conclusion_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb)) && (!(vx && vy))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r6_original_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb)) && (!(vx || vy))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r6_probe1_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb)) && (((vb && (!vp))
      && vf) && ((!vx) && (!vy)))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r6_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb)) && ((vp && vr) &&
      (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 7. Test the goal x ∨ y.

theorem r7_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb)) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb)) && (!(vx || vy))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r7_probe1_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb)) && (((vb && (!vp))
      && vf) && ((!vx) && (!vy)))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r7_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb)) && ((vp && vr) &&
      (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 8. Set the refinementdata premise to r ∨ s.

theorem r8_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs)) = true := by
  exact ⟨true, true, true, false, true, false, true, false, by decide⟩

theorem r8_conclusion_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs)) &&
      (!(vx || vy))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r8_probe1_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs)) &&
      (((vb && (!vp)) && vf) && ((!vx) && (!vy)))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r8_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs)) &&
      ((vp && vr) && (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 9. Test the goal x ∧ y.

theorem r9_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs)) = true := by
  exact ⟨true, true, true, false, true, false, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs)) &&
      (!(vx && vy))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, by decide⟩

theorem r9_original_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs)) &&
      (!(vx || vy))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r9_probe1_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs)) &&
      (((vb && (!vp)) && vf) && ((!vx) && (!vy)))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r9_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs)) &&
      ((vp && vr) && (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 10. Set the complement premise to (p ∧ (x ∨ y)) → ((x → s) ∧ (y → r)).

theorem r10_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs) &&
      ((!(vp && (vx || vy))) || (((!vx) || vs) && ((!vy) || vr)))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, by decide⟩

theorem r10_conclusion_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs) &&
      ((!(vp && (vx || vy))) || (((!vx) || vs) && ((!vy) || vr)))) && (!(vx && vy))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r10_original_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs) &&
      ((!(vp && (vx || vy))) || (((!vx) || vs) && ((!vy) || vr)))) && (!(vx || vy))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r10_probe1_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs) &&
      ((!(vp && (vx || vy))) || (((!vx) || vs) && ((!vy) || vr)))) && (((vb && (!vp))
      && vf) && ((!vx) && (!vy)))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

theorem r10_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && (vp && vb) && (vr || vs) &&
      ((!(vp && (vx || vy))) || (((!vx) || vs) && ((!vy) || vr)))) && ((vp && vr) &&
      (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 11. Set the vocabulary premise to b.

theorem r11_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && vb && (vr || vs) && ((!(vp &&
      (vx || vy))) || (((!vx) || vs) && ((!vy) || vr)))) = true := by
  exact ⟨false, true, true, false, false, false, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && vb && (vr || vs) && ((!(vp &&
      (vx || vy))) || (((!vx) || vs) && ((!vy) || vr)))) && (!(vx && vy))) = true := by
  exact ⟨false, true, true, false, false, false, true, false, by decide⟩

theorem r11_original_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && vb && (vr || vs) && ((!(vp &&
      (vx || vy))) || (((!vx) || vs) && ((!vy) || vr)))) && (!(vx || vy))) = true := by
  exact ⟨false, true, true, false, false, false, true, false, by decide⟩

theorem r11_probe1_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && vb && (vr || vs) && ((!(vp &&
      (vx || vy))) || (((!vx) || vs) && ((!vy) || vr)))) && (((vb && (!vp)) && vf) &&
      ((!vx) && (!vy)))) = true := by
  exact ⟨false, true, true, false, false, false, true, false, by decide⟩

theorem r11_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vf && vb && (vr || vs) && ((!(vp &&
      (vx || vy))) || (((!vx) || vs) && ((!vy) || vr)))) && ((vp && vr) && (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Round 12. Remove the closure premise.

theorem r12_premises_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    ((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vb && (vr || vs) && ((!(vp && (vx ||
      vy))) || (((!vx) || vs) && ((!vy) || vr)))) = true := by
  exact ⟨false, true, true, false, false, false, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vb && (vr || vs) && ((!(vp && (vx ||
      vy))) || (((!vx) || vs) && ((!vy) || vr)))) && (!(vx && vy))) = true := by
  exact ⟨false, true, true, false, false, false, false, false, by decide⟩

theorem r12_original_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vb && (vr || vs) && ((!(vp && (vx ||
      vy))) || (((!vx) || vs) && ((!vy) || vr)))) && (!(vx || vy))) = true := by
  exact ⟨false, true, true, false, false, false, false, false, by decide⟩

theorem r12_probe1_witness : ∃ vp vb vr vs vx vy vf vu : Bool,
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vb && (vr || vs) && ((!(vp && (vx ||
      vy))) || (((!vx) || vs) && ((!vy) || vr)))) && (((vb && (!vp)) && vf) && ((!vx)
      && (!vy)))) = true := by
  exact ⟨false, true, true, false, false, false, true, false, by decide⟩

theorem r12_probe2_excluded (vp vb vr vs vx vy vf vu : Bool) :
    (((vp || vb) && (((!(vp && vr)) || vx) && ((!(vp && vs)) || vy)) && ((!(vu && vf))
      || (vx && vy)) && ((!(vx && vy)) || vf) && vb && (vr || vs) && ((!(vp && (vx ||
      vy))) || (((!vx) || vs) && ((!vy) || vr)))) && ((vp && vr) && (!vx))) = false := by
  first
  | grind
  | (revert vp vb vr vs vx vy vf vu; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vx vy : Bool,
    ((vx || vy)) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_for_p1_possible : ∃ vp vb vx vy vf : Bool,
    ((((vb && (!vp)) && vf) && ((!vx) && (!vy)))) = true := by
  exact ⟨false, true, false, false, true, by decide⟩

theorem p2_possible : ∃ vp vr vx : Bool,
    ((!((vp && vr) && (!vx)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vp vb vx vy vf : Bool) :
    ((vx || vy) && (((vb && (!vp)) && vf) && ((!vx) && (!vy)))) = false := by
  first
  | grind
  | (revert vp vb vx vy vf; decide +kernel)

theorem g_p2_possible : ∃ vp vr vx vy : Bool,
    ((vx || vy) && (!((vp && vr) && (!vx)))) = true := by
  exact ⟨false, false, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vp vb vr vx vy vf : Bool,
    ((!((vp && vr) && (!vx))) && (((vb && (!vp)) && vf) && ((!vx) && (!vy)))) = true := by
  exact ⟨false, true, false, false, false, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vp vb vr vx vy vf : Bool) :
    ((vx || vy) && (!((vp && vr) && (!vx))) && (((vb && (!vp)) && vf) && ((!vx) &&
      (!vy)))) = false := by
  first
  | grind
  | (revert vp vb vr vx vy vf; decide +kernel)

end Philosophy.Tests.Boolean.AnomalousMonism
