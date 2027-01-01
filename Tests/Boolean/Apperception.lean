module

import Init

/-!
# Kant · Unity of apperception

Can two contemporaries inherit the whole past yet lack a common act?

A fork delivers earlier contents to L and R. Each accesses a new occurrence of their own at the
same time. Only these recipients can cover the resulting collection. Joint synthesis means one
possible act covering it. The model omits reflective awareness and persistence of substance.

## Boolean variables

* `va` — L inherits all earlier contents
* `vb` — R inherits all earlier contents
* `vx` — L accesses R’s new occurrence
* `vy` — R accesses L’s new occurrence
* `vf` — L can fuse available contents
* `vg` — R can fuse available contents
* `vl` — L can synthesize all occurrences
* `vr` — R can synthesize all occurrences

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* past — `(a ∧ b)`
* fusion — `(f ∧ g)`
* access — `(¬x ∧ ¬y)`
* assembly — `((l ↔ (a ∧ (x ∧ f))) ∧ (r ↔ (b ∧ (y ∧ g))))`

Initial goal G — `(l ∨ r)`

* P1 (allow) — `a ∧ b ∧ ¬x ∧ ¬y ∧ f ∧ g ∧ ¬l ∧ ¬r`
* P2 (forbid) — `(l ∧ ¬x) ∨ (r ∧ ¬y)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Apperception

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && (vf && vg) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg))))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && (vf && vg) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg))))) && (!(vl || vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && (vf && vg) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg))))) && (((((((va && vb) && (!vx)) && (!vy)) && vf) &&
      vg) && (!vl)) && (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r0_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vf && vg) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg))))) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 1. Test the goal ((a ∧ f) ∧ (b ∧ g)).

theorem r1_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && (vf && vg) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg))))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r1_conclusion_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vf && vg) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg))))) && (!((va && vf) && (vb && vg)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r1_original_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && (vf && vg) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg))))) && (!(vl || vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && (vf && vg) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg))))) && (((((((va && vb) && (!vx)) && (!vy)) && vf) &&
      vg) && (!vl)) && (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r1_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vf && vg) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg))))) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 2. Remove the fusion premise.

theorem r2_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg))))) = true := by
  exact ⟨true, true, false, false, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg))))) && (!((va && vf) && (vb && vg)))) = true := by
  exact ⟨true, true, false, false, false, false, false, false, by decide⟩

theorem r2_original_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg))))) && (!(vl || vr))) = true := by
  exact ⟨true, true, false, false, false, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg))))) && (((((((va && vb) && (!vx)) && (!vy)) && vf) && vg) && (!vl))
      && (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r2_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg))))) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 3. Set the fusion premise to (f ∨ g).

theorem r3_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (vf || vg)) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (vf || vg)) && (!((va && vf) && (vb && vg)))) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r3_original_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (vf || vg)) && (!(vl || vr))) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (vf || vg)) && (((((((va && vb) && (!vx)) && (!vy)) && vf) &&
      vg) && (!vl)) && (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r3_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (vf || vg)) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 4. Test the goal ((a ∧ f) ∨ (b ∧ g)).

theorem r4_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (vf || vg)) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r4_conclusion_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (vf || vg)) && (!((va && vf) || (vb && vg)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r4_original_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (vf || vg)) && (!(vl || vr))) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r4_probe1_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (vf || vg)) && (((((((va && vb) && (!vx)) && (!vy)) && vf) &&
      vg) && (!vl)) && (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r4_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((!vx) && (!vy)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (vf || vg)) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 5. Set the access premise to (x ∨ y).

theorem r5_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (vf || vg)) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r5_conclusion_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (vf || vg)) && (!((va && vf) || (vb && vg)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r5_original_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (vf || vg)) && (!(vl || vr))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r5_probe1_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (vf || vg)) && (((((((va && vb) && (!vx)) && (!vy)) && vf) && vg) &&
      (!vl)) && (!vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r5_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (vf || vg)) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 6. Test the goal (l ∨ r).

theorem r6_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (vf || vg)) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (vf || vg)) && (!(vl || vr))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r6_probe1_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (vf || vg)) && (((((((va && vb) && (!vx)) && (!vy)) && vf) && vg) &&
      (!vl)) && (!vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r6_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (vf || vg)) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 7. Set the fusion premise to ((x → f) ∧ (y → g)).

theorem r7_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (((!vx) || vf) && ((!vy) || vg))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, by decide⟩

theorem r7_conclusion_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!(vl || vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r7_probe1_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (((((((va && vb) && (!vx)) &&
      (!vy)) && vf) && vg) && (!vl)) && (!vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r7_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (((!vx) || vf) && ((!vy) || vg))) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 8. Test the goal ((l ∨ r) ∧ ¬(l ∧ r)).

theorem r8_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (((!vx) || vf) && ((!vy) || vg))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!((vl || vr) && (!(vl && vr))))) = true := by
  exact ⟨true, true, true, true, true, true, true, true, by decide⟩

theorem r8_original_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!(vl || vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r8_probe1_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (((((((va && vb) && (!vx)) &&
      (!vy)) && vf) && vg) && (!vl)) && (!vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r8_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && (vx || vy) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy &&
      vg)))) && (((!vx) || vf) && ((!vy) || vg))) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 9. Set the access premise to ((x ∨ y) ∧ ¬(x ∧ y)).

theorem r9_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && ((vx || vy) && (!(vx && vy))) && ((vl == (va && (vx && vf))) && (vr
      == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, by decide⟩

theorem r9_conclusion_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((vx || vy) && (!(vx && vy))) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!((vl ||
      vr) && (!(vl && vr))))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r9_original_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((vx || vy) && (!(vx && vy))) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!(vl ||
      vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r9_probe1_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((vx || vy) && (!(vx && vy))) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (((((((va &&
      vb) && (!vx)) && (!vy)) && vf) && vg) && (!vl)) && (!vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r9_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((vx || vy) && (!(vx && vy))) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && ((vl &&
      (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 10. Set the past premise to (a ∨ b).

theorem r10_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va || vb) && ((vx || vy) && (!(vx && vy))) && ((vl == (va && (vx && vf))) && (vr
      == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) = true := by
  exact ⟨false, true, true, false, true, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va || vb) && ((vx || vy) && (!(vx && vy))) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!((vl ||
      vr) && (!(vl && vr))))) = true := by
  exact ⟨false, true, true, false, true, false, false, false, by decide⟩

theorem r10_original_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va || vb) && ((vx || vy) && (!(vx && vy))) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!(vl ||
      vr))) = true := by
  exact ⟨false, true, true, false, true, false, false, false, by decide⟩

theorem r10_probe1_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va || vb) && ((vx || vy) && (!(vx && vy))) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (((((((va &&
      vb) && (!vx)) && (!vy)) && vf) && vg) && (!vl)) && (!vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r10_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va || vb) && ((vx || vy) && (!(vx && vy))) && ((vl == (va && (vx && vf))) &&
      (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && ((vl &&
      (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 11. Set the past premise to ((x → a) ∧ (y → b)).

theorem r11_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((((!vx) || va) && ((!vy) || vb)) && ((vx || vy) && (!(vx && vy))) && ((vl == (va
      && (vx && vf))) && (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) ||
      vg))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r11_conclusion_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((((!vx) || va) && ((!vy) || vb)) && ((vx || vy) && (!(vx && vy))) && ((vl == (va
      && (vx && vf))) && (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) ||
      vg))) && (!((vl || vr) && (!(vl && vr))))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r11_original_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((((!vx) || va) && ((!vy) || vb)) && ((vx || vy) && (!(vx && vy))) && ((vl == (va
      && (vx && vf))) && (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) ||
      vg))) && (!(vl || vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r11_probe1_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((((!vx) || va) && ((!vy) || vb)) && ((vx || vy) && (!(vx && vy))) && ((vl == (va
      && (vx && vf))) && (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) ||
      vg))) && (((((((va && vb) && (!vx)) && (!vy)) && vf) && vg) && (!vl)) && (!vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r11_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((((!vx) || va) && ((!vy) || vb)) && ((vx || vy) && (!(vx && vy))) && ((vl == (va
      && (vx && vf))) && (vr == (vb && (vy && vg)))) && (((!vx) || vf) && ((!vy) ||
      vg))) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 12. Remove the access premise.

theorem r12_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((((!vx) || va) && ((!vy) || vb)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((((!vx) || va) && ((!vy) || vb)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!((vl || vr) && (!(vl &&
      vr))))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r12_original_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((((!vx) || va) && ((!vy) || vb)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!(vl || vr))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r12_probe1_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((((!vx) || va) && ((!vy) || vb)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (((((((va && vb) && (!vx))
      && (!vy)) && vf) && vg) && (!vl)) && (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r12_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((((!vx) || va) && ((!vy) || vb)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && ((vl && (!vx)) || (vr &&
      (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 13. Test the goal (((l ∨ r) ↔ (x ∨ y)) ∧ ((l ∧ r) ↔ (x ∧ y))).

theorem r13_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((((!vx) || va) && ((!vy) || vb)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r13_conclusion_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((((!vx) || va) && ((!vy) || vb)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!(((vl || vr) == (vx ||
      vy)) && ((vl && vr) == (vx && vy))))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r13_original_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((((!vx) || va) && ((!vy) || vb)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (!(vl || vr))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r13_probe1_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((((!vx) || va) && ((!vy) || vb)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && (((((((va && vb) && (!vx))
      && (!vy)) && vf) && vg) && (!vl)) && (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r13_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((((!vx) || va) && ((!vy) || vb)) && ((vl == (va && (vx && vf))) && (vr == (vb &&
      (vy && vg)))) && (((!vx) || vf) && ((!vy) || vg))) && ((vl && (!vx)) || (vr &&
      (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 14. Set the past premise to (a ∧ b).

theorem r14_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy && vg)))) &&
      (((!vx) || vf) && ((!vy) || vg))) = true := by
  exact ⟨true, true, false, false, false, false, false, false, by decide⟩

theorem r14_conclusion_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy && vg)))) &&
      (((!vx) || vf) && ((!vy) || vg))) && (!(((vl || vr) == (vx || vy)) && ((vl &&
      vr) == (vx && vy))))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r14_original_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy && vg)))) &&
      (((!vx) || vf) && ((!vy) || vg))) && (!(vl || vr))) = true := by
  exact ⟨true, true, false, false, false, false, false, false, by decide⟩

theorem r14_probe1_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy && vg)))) &&
      (((!vx) || vf) && ((!vy) || vg))) && (((((((va && vb) && (!vx)) && (!vy)) && vf)
      && vg) && (!vl)) && (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r14_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy && vg)))) &&
      (((!vx) || vf) && ((!vy) || vg))) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Round 15. Set the fusion premise to (f ∧ g).

theorem r15_premises_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    ((va && vb) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy && vg)))) && (vf
      && vg)) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r15_conclusion_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy && vg)))) && (vf
      && vg)) && (!(((vl || vr) == (vx || vy)) && ((vl && vr) == (vx && vy))))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem r15_original_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy && vg)))) && (vf
      && vg)) && (!(vl || vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r15_probe1_witness : ∃ va vb vx vy vf vg vl vr : Bool,
    (((va && vb) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy && vg)))) && (vf
      && vg)) && (((((((va && vb) && (!vx)) && (!vy)) && vf) && vg) && (!vl)) &&
      (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r15_probe2_excluded (va vb vx vy vf vg vl vr : Bool) :
    (((va && vb) && ((vl == (va && (vx && vf))) && (vr == (vb && (vy && vg)))) && (vf
      && vg)) && ((vl && (!vx)) || (vr && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vl vr : Bool,
    ((vl || vr)) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vx vy vf vg vl vr : Bool,
    ((((((((va && vb) && (!vx)) && (!vy)) && vf) && vg) && (!vl)) && (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem p2_possible : ∃ vx vy vl vr : Bool,
    ((!((vl && (!vx)) || (vr && (!vy))))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vx vy vf vg vl vr : Bool) :
    ((vl || vr) && (((((((va && vb) && (!vx)) && (!vy)) && vf) && vg) && (!vl)) &&
      (!vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

theorem g_p2_possible : ∃ vx vy vl vr : Bool,
    ((vl || vr) && (!((vl && (!vx)) || (vr && (!vy))))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vx vy vf vg vl vr : Bool,
    ((!((vl && (!vx)) || (vr && (!vy)))) && (((((((va && vb) && (!vx)) && (!vy)) &&
      vf) && vg) && (!vl)) && (!vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vx vy vf vg vl vr : Bool) :
    ((vl || vr) && (!((vl && (!vx)) || (vr && (!vy)))) && (((((((va && vb) && (!vx))
      && (!vy)) && vf) && vg) && (!vl)) && (!vr))) = false := by
  first
  | grind
  | (revert va vb vx vy vf vg vl vr; decide +kernel)

end Philosophy.Tests.Boolean.Apperception
