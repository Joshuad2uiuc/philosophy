module

import Init

/-!
# Kyburg · The lottery paradox

Can two spoken loss reports survive a common question?

Three possible winners A, B, C. A is distinguished throughout. B and C start in one cell. The
support is the union of cells taken seriously for acceptance. A loss report is licensed only
when expressible and true on that support. No probabilities are inferred.

## Boolean variables

* `vs` — B and C distinguished
* `va` — A in support
* `vb` — B in support
* `vc` — C in support
* `vx` — loss of A licensed
* `vy` — loss of B licensed
* `vj` — both losses jointly licensed

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* possible — `(a ∨ b) ∨ c`
* cells — `¬s → (b ↔ c)`
* question — `¬s`
* focus — `¬a`
* first — `x ↔ ¬a`
* second — `y ↔ (s ∧ ¬b)`
* joint — `j ↔ (s ∧ (¬a ∧ ¬b))`

Initial goal G — `x ∧ ¬y`

* P1 (allow) — `(s ∧ c) ∧ ((x ∧ y) ∧ j)`
* P2 (forbid) — `¬s ∧ y`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Lottery

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && (!vs) && (!va) && (vx == (!va))
      && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) = true := by
  exact ⟨false, false, true, true, true, false, false, by decide⟩

theorem r0_conclusion_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && (!vs) && (!va) && (vx ==
      (!va)) && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && (!(vx &&
      (!vy)))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r0_probe1_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && (!vs) && (!va) && (vx ==
      (!va)) && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && ((vs &&
      vc) && ((vx && vy) && vj))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r0_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && (!vs) && (!va) && (vx ==
      (!va)) && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && ((!vs)
      && vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 1. Test the goal x ∧ ¬s.

theorem r1_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && (!vs) && (!va) && (vx == (!va))
      && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) = true := by
  exact ⟨false, false, true, true, true, false, false, by decide⟩

theorem r1_conclusion_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && (!vs) && (!va) && (vx ==
      (!va)) && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && (!(vx &&
      (!vs)))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r1_original_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && (!vs) && (!va) && (vx ==
      (!va)) && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && (!(vx &&
      (!vy)))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r1_probe1_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && (!vs) && (!va) && (vx ==
      (!va)) && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && ((vs &&
      vc) && ((vx && vy) && vj))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r1_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && (!vs) && (!va) && (vx ==
      (!va)) && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && ((!vs)
      && vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 2. Set the question premise to s.

theorem r2_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (!va) && (vx == (!va)) &&
      (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (!va) && (vx == (!va))
      && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && (!(vx &&
      (!vs)))) = true := by
  exact ⟨true, false, true, false, true, false, false, by decide⟩

theorem r2_original_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (!va) && (vx == (!va))
      && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && (!(vx &&
      (!vy)))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r2_probe1_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (!va) && (vx == (!va))
      && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && ((vs && vc) &&
      ((vx && vy) && vj))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r2_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (!va) && (vx == (!va))
      && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && ((!vs) && vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 3. Test the goal x ∧ ¬j.

theorem r3_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (!va) && (vx == (!va)) &&
      (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, true, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (!va) && (vx == (!va))
      && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && (!(vx &&
      (!vj)))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r3_original_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (!va) && (vx == (!va))
      && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && (!(vx &&
      (!vy)))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r3_probe1_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (!va) && (vx == (!va))
      && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && ((vs && vc) &&
      ((vx && vy) && vj))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r3_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (!va) && (vx == (!va))
      && (vy == (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && ((!vs) && vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 4. Remove the focus premise.

theorem r4_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && (!(vx && (!vj)))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r4_original_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && (!(vx && (!vy)))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r4_probe1_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && ((vs && vc) && ((vx &&
      vy) && vj))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r4_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb))))) && ((!vs) && vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 5. Set the residue premise to b ∧ c.

theorem r5_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && (!(vx &&
      (!vj)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r5_original_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && (!(vx &&
      (!vy)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r5_probe1_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && ((vs && vc)
      && ((vx && vy) && vj))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r5_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && ((!vs) &&
      vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 6. Test the goal ¬y ∧ ¬j.

theorem r6_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r6_conclusion_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && (!((!vy) &&
      (!vj)))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r6_original_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && (!(vx &&
      (!vy)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r6_probe1_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && ((vs && vc)
      && ((vx && vy) && vj))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r6_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && ((!vs) &&
      vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 7. Set the symmetry premise to (a ↔ b) ∧ (b ↔ c).

theorem r7_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc) && ((va == vb)
      && (vb == vc))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r7_conclusion_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc) && ((va == vb)
      && (vb == vc))) && (!((!vy) && (!vj)))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r7_original_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc) && ((va == vb)
      && (vb == vc))) && (!(vx && (!vy)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r7_probe1_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc) && ((va == vb)
      && (vb == vc))) && ((vs && vc) && ((vx && vy) && vj))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r7_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc) && ((va == vb)
      && (vb == vc))) && ((!vs) && vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 8. Test the goal (¬x ∧ ¬y) ∧ ¬j.

theorem r8_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc) && ((va == vb)
      && (vb == vc))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r8_conclusion_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc) && ((va == vb)
      && (vb == vc))) && (!(((!vx) && (!vy)) && (!vj)))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r8_original_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc) && ((va == vb)
      && (vb == vc))) && (!(vx && (!vy)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r8_probe1_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc) && ((va == vb)
      && (vb == vc))) && ((vs && vc) && ((vx && vy) && vj))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r8_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc) && ((va == vb)
      && (vb == vc))) && ((!vs) && vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 9. Remove the symmetry premise.

theorem r9_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && (!(((!vx)
      && (!vy)) && (!vj)))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r9_original_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && (!(vx &&
      (!vy)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r9_probe1_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && ((vs && vc)
      && ((vx && vy) && vj))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r9_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (vb && vc)) && ((!vs) &&
      vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 10. Set the residue premise to (¬a ∧ ¬b) ∧ c.

theorem r10_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (((!va) && (!vb)) && vc)) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r10_conclusion_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (((!va) && (!vb)) && vc))
      && (!(((!vx) && (!vy)) && (!vj)))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r10_original_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (((!va) && (!vb)) && vc))
      && (!(vx && (!vy)))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r10_probe1_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (((!va) && (!vb)) && vc))
      && ((vs && vc) && ((vx && vy) && vj))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r10_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (((!va) && (!vb)) && vc))
      && ((!vs) && vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Round 11. Test the goal (x ∧ y) ∧ j.

theorem r11_premises_witness : ∃ vs va vb vc vx vy vj : Bool,
    (((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (((!va) && (!vb)) && vc)) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r11_conclusion_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (((!va) && (!vb)) && vc))
      && (!((vx && vy) && vj))) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

theorem r11_original_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (((!va) && (!vb)) && vc))
      && (!(vx && (!vy)))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r11_probe1_witness : ∃ vs va vb vc vx vy vj : Bool,
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (((!va) && (!vb)) && vc))
      && ((vs && vc) && ((vx && vy) && vj))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r11_probe2_excluded (vs va vb vc vx vy vj : Bool) :
    ((((va || vb) || vc) && ((!(!vs)) || (vb == vc)) && vs && (vx == (!va)) && (vy ==
      (vs && (!vb))) && (vj == (vs && ((!va) && (!vb)))) && (((!va) && (!vb)) && vc))
      && ((!vs) && vy)) = false := by
  first
  | grind
  | (revert vs va vb vc vx vy vj; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vx vy : Bool,
    ((vx && (!vy))) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_for_p1_possible : ∃ vs vc vx vy vj : Bool,
    (((vs && vc) && ((vx && vy) && vj))) = true := by
  exact ⟨true, true, true, true, true, by decide⟩

theorem p2_possible : ∃ vs vy : Bool,
    ((!((!vs) && vy))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_impossible (vs vc vx vy vj : Bool) :
    ((vx && (!vy)) && ((vs && vc) && ((vx && vy) && vj))) = false := by
  first
  | grind
  | (revert vs vc vx vy vj; decide +kernel)

theorem g_p2_possible : ∃ vs vx vy : Bool,
    ((vx && (!vy)) && (!((!vs) && vy))) = true := by
  exact ⟨false, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vs vc vx vy vj : Bool,
    ((!((!vs) && vy)) && ((vs && vc) && ((vx && vy) && vj))) = true := by
  exact ⟨true, true, true, true, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vs vc vx vy vj : Bool) :
    ((vx && (!vy)) && (!((!vs) && vy)) && ((vs && vc) && ((vx && vy) && vj))) = false := by
  first
  | grind
  | (revert vs vc vx vy vj; decide +kernel)

end Philosophy.Tests.Boolean.Lottery
