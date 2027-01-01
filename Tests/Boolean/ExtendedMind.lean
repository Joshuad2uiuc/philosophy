module

import Init

/-!
# Clark and Chalmers · The extended mind

Does a fast memory still anchor Otto after a second correction?

Otto, a trusted directory and a fast internal memory guide the same original trip to 53rd
Street. All immediately follow the first correction to 54th. The directory follows Otto after
the second correction. The endorsed internal benchmark counts as a prior belief. Belief
variables always concern the original address before correction.

## Boolean variables

* `va` — Otto follows second correction to 55th
* `vb` — fast memory follows second correction
* `ve` — Otto originally endorsed the entry
* `vd` — directory entry originally endorsed
* `vr` — profile includes second response
* `vt` — profile includes endorsement
* `vx` — Otto credited with original belief
* `vy` — directory user credited with original belief
* `vq` — fast internal memory credited

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* benchmark — `q`
* evidence — `a ∧ e`
* provenance — `¬d`
* profile — `¬r ∧ t`
* otto — `((¬r ∨ (a ↔ b)) ∧ (¬t ∨ e)) → (x ↔ q)`
* directory — `((¬r ∨ (a ↔ b)) ∧ (¬t ∨ d)) → (y ↔ q)`
* parity — `(¬t ∨ (e ↔ d)) → (x ↔ y)`

Initial goal G — `x`

* P1 (allow) — `((a ∧ ¬b) ∧ (r ∧ t)) ∧ (x ∧ ¬y)`
* P2 (forbid) — `((a ∧ b) ∧ (e ∧ q)) ∧ ¬x`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ExtendedMind

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && ((!vr) && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, true, by decide⟩

theorem r0_conclusion_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && ((!vr) && vt) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (!vx)) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r0_probe1_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && ((!vr) && vt) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (((va && (!vb))
      && (vr && vt)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r0_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && ((!vr) && vt) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (((va && vb) &&
      (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 1. Test the goal x ∧ ¬y.

theorem r1_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && ((!vr) && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, true, by decide⟩

theorem r1_conclusion_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && ((!vr) && vt) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (!(vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, true, by decide⟩

theorem r1_original_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && ((!vr) && vt) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (!vx)) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r1_probe1_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && ((!vr) && vt) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (((va && (!vb))
      && (vr && vt)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r1_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && ((!vr) && vt) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (((va && vb) &&
      (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 2. Set the profile premise to r ∧ t.

theorem r2_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (!(vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem r2_original_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (!vx)) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem r2_probe1_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (((va && (!vb)) && (vr
      && vt)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, true, by decide⟩

theorem r2_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (((va && vb) && (ve &&
      vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 3. Test the goal x.

theorem r3_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem r3_conclusion_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (!vx)) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem r3_probe1_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (((va && (!vb)) && (vr
      && vt)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, true, by decide⟩

theorem r3_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) && (((va && vb) && (ve &&
      vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 4. Set the interference premise to ¬b.

theorem r4_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (!vx)) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem r4_probe1_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (((va && (!vb))
      && (vr && vt)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, true, by decide⟩

theorem r4_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (((va && vb) &&
      (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 5. Test the goal ¬x.

theorem r5_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (!(!vx))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, true, by decide⟩

theorem r5_original_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (!vx)) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem r5_probe1_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (((va && (!vb))
      && (vr && vt)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, true, by decide⟩

theorem r5_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (((va && vb) &&
      (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 6. Set the profile premise to r ∧ ¬t.

theorem r6_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) &&
      (!(!vx))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, true, by decide⟩

theorem r6_original_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (!vx)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, true, by decide⟩

theorem r6_probe1_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (((va &&
      (!vb)) && (vr && vt)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r6_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (((va &&
      vb) && (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 7. Test the goal x ↔ y.

theorem r7_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, true, by decide⟩

theorem r7_conclusion_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (!(vx ==
      vy))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r7_original_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (!vx)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, true, by decide⟩

theorem r7_probe1_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (((va &&
      (!vb)) && (vr && vt)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r7_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vb)) && (((va &&
      vb) && (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 8. Set the interference premise to b.

theorem r8_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) = true := by
  exact ⟨true, true, true, false, true, false, true, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!(vx ==
      vy))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r8_original_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!vx)) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r8_probe1_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va &&
      (!vb)) && (vr && vt)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r8_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va &&
      vb) && (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 9. Test the goal x ∧ y.

theorem r9_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) = true := by
  exact ⟨true, true, true, false, true, false, true, true, true, by decide⟩

theorem r9_conclusion_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!(vx &&
      vy))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r9_original_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!vx)) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r9_probe1_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va &&
      (!vb)) && (vr && vt)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r9_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && (!vt)) && ((!(((!vr) || (va == vb)) &&
      ((!vt) || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd)))
      || (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va &&
      vb) && (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 10. Set the profile premise to r ∧ t.

theorem r10_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) = true := by
  exact ⟨true, true, true, false, true, true, true, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!(vx && vy))) = true := by
  exact ⟨true, true, true, false, true, true, true, false, true, by decide⟩

theorem r10_original_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!vx)) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r10_probe1_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va && (!vb)) &&
      (vr && vt)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r10_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va && vb) &&
      (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 11. Set the provenance premise to d.

theorem r11_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) = true := by
  exact ⟨true, true, true, true, true, true, true, true, true, by decide⟩

theorem r11_conclusion_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!(vx && vy))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r11_original_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!vx)) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r11_probe1_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va && (!vb)) &&
      (vr && vt)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r11_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && ve) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va && vb) && (ve
      && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 12. Set the evidence premise to a ∧ ¬e.

theorem r12_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && (!ve)) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) = true := by
  exact ⟨true, true, false, true, true, true, false, true, true, by decide⟩

theorem r12_conclusion_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && (!ve)) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!(vx && vy))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, true, by decide⟩

theorem r12_original_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && (!ve)) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!vx)) = true := by
  exact ⟨true, true, false, true, true, true, false, true, true, by decide⟩

theorem r12_probe1_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && (!ve)) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va && (!vb)) &&
      (vr && vt)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r12_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && (!ve)) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va && vb) &&
      (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Round 13. Test the goal y.

theorem r13_premises_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && (!ve)) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy ==
      vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) = true := by
  exact ⟨true, true, false, true, true, true, false, true, true, by decide⟩

theorem r13_conclusion_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && (!ve)) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!vy)) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r13_original_witness : ∃ va vb ve vd vr vt vx vy vq : Bool,
    ((vq && (va && (!ve)) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (!vx)) = true := by
  exact ⟨true, true, false, true, true, true, false, true, true, by decide⟩

theorem r13_probe1_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && (!ve)) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va && (!vb)) &&
      (vr && vt)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem r13_probe2_excluded (va vb ve vd vr vt vx vy vq : Bool) :
    ((vq && (va && (!ve)) && vd && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && vb) && (((va && vb) &&
      (ve && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vx : Bool,
    (vx) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vr vt vx vy : Bool,
    ((((va && (!vb)) && (vr && vt)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, true, true, false, by decide⟩

theorem p2_possible : ∃ va vb ve vx vq : Bool,
    ((!(((va && vb) && (ve && vq)) && (!vx)))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vr vt vx vy : Bool,
    (vx && (((va && (!vb)) && (vr && vt)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, true, true, false, by decide⟩

theorem g_p2_possible : ∃ va vb ve vx vq : Bool,
    (vx && (!(((va && vb) && (ve && vq)) && (!vx)))) = true := by
  exact ⟨false, false, false, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb ve vr vt vx vy vq : Bool,
    ((!(((va && vb) && (ve && vq)) && (!vx))) && (((va && (!vb)) && (vr && vt)) && (vx
      && (!vy)))) = true := by
  exact ⟨true, false, false, true, true, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb ve vr vt vx vy vq : Bool,
    (vx && (!(((va && vb) && (ve && vq)) && (!vx))) && (((va && (!vb)) && (vr && vt))
      && (vx && (!vy)))) = true := by
  exact ⟨true, false, false, true, true, true, false, false, by decide⟩

-- Combined premises using round 2 as the reference. Test G and the raw probe patterns.
-- benchmark — q
-- evidence — a ∧ e
-- provenance — ¬d
-- profile — r ∧ t
-- otto — ((¬r ∨ (b → a)) ∧ (¬t ∨ e)) → (x ↔ q)
-- directory — ((¬r ∨ (b → a)) ∧ (¬t ∨ d)) → (y ↔ q)
-- parity — (¬t ∨ (e ↔ d)) → (x ↔ y)

theorem combined_possible : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || ((!vb) || va)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || ((!vb) || va)) && ((!vt) || vd))) ||
      (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, true, by decide⟩

theorem combined_failure_impossible (va vb ve vd vr vt vx vy vq : Bool) :
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || ((!vb) || va)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || ((!vb) || va)) && ((!vt) || vd))) ||
      (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vx)) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem combined_p1_possible : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || ((!vb) || va)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || ((!vb) || va)) && ((!vt) || vd))) ||
      (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (((va && (!vb)) &&
      (vr && vt)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, true, by decide⟩

theorem combined_p2_impossible (va vb ve vd vr vt vx vy vq : Bool) :
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || ((!vb) || va)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || ((!vb) || va)) && ((!vt) || vd))) ||
      (vy == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (((va && vb) && (ve
      && vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Reversion 1. Restore otto to ((¬r ∨ (a ↔ b)) ∧ (¬t ∨ e)) → (x ↔ q). Keep the other combined
--   premises.

theorem revert1_possible : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || ((!vb) || va)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem revert1_failure_possible : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || ((!vb) || va)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vx)) = true := by
  exact ⟨true, false, true, false, true, true, false, false, true, by decide⟩

theorem revert1_p1_possible : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || ((!vb) || va)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (((va && (!vb)) && (vr &&
      vt)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, true, by decide⟩

theorem revert1_p2_impossible (va vb ve vd vr vt vx vy vq : Bool) :
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || (va == vb)) && ((!vt) ||
      ve))) || (vx == vq)) && ((!(((!vr) || ((!vb) || va)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (((va && vb) && (ve &&
      vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

-- Reversion 2. Restore directory to ((¬r ∨ (a ↔ b)) ∧ (¬t ∨ d)) → (y ↔ q). Keep the other
--   combined premises.

theorem revert2_possible : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || ((!vb) || va)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, true, by decide⟩

theorem revert2_failure_impossible (va vb ve vd vr vt vx vy vq : Bool) :
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || ((!vb) || va)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (!vx)) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

theorem revert2_p1_possible : ∃ va vb ve vd vr vt vx vy vq : Bool,
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || ((!vb) || va)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (((va && (!vb)) && (vr &&
      vt)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, true, by decide⟩

theorem revert2_p2_impossible (va vb ve vd vr vt vx vy vq : Bool) :
    (vq && (va && ve) && (!vd) && (vr && vt) && ((!(((!vr) || ((!vb) || va)) && ((!vt)
      || ve))) || (vx == vq)) && ((!(((!vr) || (va == vb)) && ((!vt) || vd))) || (vy
      == vq)) && ((!((!vt) || (ve == vd))) || (vx == vy)) && (((va && vb) && (ve &&
      vq)) && (!vx))) = false := by
  first
  | grind
  | (revert va vb ve vd vr vt vx vy vq; decide +kernel)

end Philosophy.Tests.Boolean.ExtendedMind
