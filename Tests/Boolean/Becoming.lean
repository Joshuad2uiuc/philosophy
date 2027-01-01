module

import Init

/-!
# Hegel · Being, nothing and becoming

Do two relative changes identify a named origin?

Two hypothetical three-place records with blank descriptions. True at a place means being, false
means nothing. Compare relative changes, a position marker and a separate pair of endorsements.

## Boolean variables

* `vx` — first record begins in being
* `vy` — first middle is being
* `vz` — first endpoint is being
* `va` — second record begins in being
* `vb` — second middle is being
* `vc` — second endpoint is being
* `vp` — being is endorsed
* `vq` — nothing is endorsed

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* left — `(x ↔ y) ↔ (a ↔ b)`
* right — `(y ↔ z) ↔ (b ↔ c)`
* cover — `p ∨ q`
* substitute — `p ↔ q`

Initial goal G — `x ↔ a`

* P1 (allow) — `(¬(x ↔ y) ∧ ¬(y ↔ z)) ∧ (¬(x ↔ a) ∧ (¬(y ↔ b) ∧ ¬(z ↔ c)))`
* P2 (forbid) — `((z ↔ c) ∧ ((y ↔ z) ↔ (b ↔ c))) ∧ (((x ↔ y) ↔ (a ↔ b)) ∧ ¬(x ↔ a))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Becoming

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq)) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r0_conclusion_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq)) && (!(vx == va))) = true := by
  exact ⟨true, true, true, false, false, false, true, true, by decide⟩

theorem r0_probe1_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq)) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) && ((!(vy == vb)) &&
      (!(vz == vc)))))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r0_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq)) && (((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) == (va ==
      vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 1. Set the proper premise to ¬(x ↔ y).

theorem r1_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r1_conclusion_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (!(vx == va))) = true := by
  exact ⟨false, true, true, true, false, false, true, true, by decide⟩

theorem r1_probe1_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) &&
      ((!(vy == vb)) && (!(vz == vc)))))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r1_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx ==
      vy) == (va == vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 2. Set the again premise to ¬(y ↔ z).

theorem r2_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (!(vy == vz))) = true := by
  exact ⟨false, true, false, false, true, false, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (!(vy == vz))) && (!(vx == va))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r2_probe1_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (!(vy == vz))) && (((!(vx == vy)) && (!(vy == vz))) &&
      ((!(vx == va)) && ((!(vy == vb)) && (!(vz == vc)))))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r2_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (!(vy == vz))) && (((vz == vc) && ((vy == vz) == (vb ==
      vc))) && (((vx == vy) == (va == vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 3. Test the goal (x ↔ z) ∧ (a ↔ c).

theorem r3_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (!(vy == vz))) = true := by
  exact ⟨false, true, false, false, true, false, true, true, by decide⟩

theorem r3_conclusion_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (!(vy == vz))) && (!((vx == vz) && (va == vc)))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r3_original_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (!(vy == vz))) && (!(vx == va))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r3_probe1_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (!(vy == vz))) && (((!(vx == vy)) && (!(vy == vz))) &&
      ((!(vx == va)) && ((!(vy == vb)) && (!(vz == vc)))))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r3_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (!(vy == vz))) && (((vz == vc) && ((vy == vz) == (vb ==
      vc))) && (((vx == vy) == (va == vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 4. Remove the again premise.

theorem r4_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (!((vx == vz) && (va == vc)))) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r4_original_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (!(vx == va))) = true := by
  exact ⟨false, true, true, true, false, false, true, true, by decide⟩

theorem r4_probe1_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) &&
      ((!(vy == vb)) && (!(vz == vc)))))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r4_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx ==
      vy) == (va == vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 5. Test the goal (x ↔ z) ↔ (a ↔ c).

theorem r5_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r5_conclusion_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (!((vx == vz) == (va == vc)))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r5_original_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (!(vx == va))) = true := by
  exact ⟨false, true, true, true, false, false, true, true, by decide⟩

theorem r5_probe1_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) &&
      ((!(vy == vb)) && (!(vz == vc)))))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r5_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy))) && (((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx ==
      vy) == (va == vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 6. Set the anchor premise to z ↔ c.

theorem r6_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (vz == vc)) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r6_conclusion_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (vz == vc)) && (!((vx == vz) == (va == vc)))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r6_original_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (vz == vc)) && (!(vx == va))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r6_probe1_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (vz == vc)) && (((!(vx == vy)) && (!(vy == vz))) &&
      ((!(vx == va)) && ((!(vy == vb)) && (!(vz == vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r6_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (vz == vc)) && (((vz == vc) && ((vy == vz) == (vb ==
      vc))) && (((vx == vy) == (va == vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 7. Test the goal x ↔ a.

theorem r7_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (vz == vc)) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r7_conclusion_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (vz == vc)) && (!(vx == va))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r7_probe1_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (vz == vc)) && (((!(vx == vy)) && (!(vy == vz))) &&
      ((!(vx == va)) && ((!(vy == vb)) && (!(vz == vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r7_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && ((vy == vz) == (vb == vc)) && (vp || vq) && (vp ==
      vq) && (!(vx == vy)) && (vz == vc)) && (((vz == vc) && ((vy == vz) == (vb ==
      vc))) && (((vx == vy) == (va == vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 8. Remove the right premise.

theorem r8_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && (vp || vq) && (vp == vq) && (!(vx == vy)) && (vz ==
      vc)) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vp == vq) && (!(vx == vy)) && (vz
      == vc)) && (!(vx == va))) = true := by
  exact ⟨false, true, false, true, false, false, true, true, by decide⟩

theorem r8_probe1_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vp == vq) && (!(vx == vy)) && (vz
      == vc)) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) && ((!(vy == vb))
      && (!(vz == vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r8_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vp == vq) && (!(vx == vy)) && (vz
      == vc)) && (((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) == (va ==
      vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 9. Test the goal p ∧ q.

theorem r9_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && (vp || vq) && (vp == vq) && (!(vx == vy)) && (vz ==
      vc)) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r9_conclusion_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vp == vq) && (!(vx == vy)) && (vz
      == vc)) && (!(vp && vq))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r9_original_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vp == vq) && (!(vx == vy)) && (vz
      == vc)) && (!(vx == va))) = true := by
  exact ⟨false, true, false, true, false, false, true, true, by decide⟩

theorem r9_probe1_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vp == vq) && (!(vx == vy)) && (vz
      == vc)) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) && ((!(vy == vb))
      && (!(vz == vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r9_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vp == vq) && (!(vx == vy)) && (vz
      == vc)) && (((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) == (va ==
      vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 10. Remove the substitute premise.

theorem r10_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc)) = true := by
  exact ⟨true, false, false, true, false, false, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc)) &&
      (!(vp && vq))) = true := by
  exact ⟨true, false, false, true, false, false, true, false, by decide⟩

theorem r10_original_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc)) &&
      (!(vx == va))) = true := by
  exact ⟨false, true, false, true, false, false, true, false, by decide⟩

theorem r10_probe1_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc)) &&
      (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) && ((!(vy == vb)) && (!(vz
      == vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r10_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc)) &&
      (((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) == (va == vb)) &&
      (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 11. Set the middle premise to y ↔ b.

theorem r11_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc) && (vy ==
      vb)) = true := by
  exact ⟨true, false, false, true, false, false, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc) && (vy
      == vb)) && (!(vp && vq))) = true := by
  exact ⟨true, false, false, true, false, false, true, false, by decide⟩

theorem r11_original_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc) && (vy
      == vb)) && (!(vx == va))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r11_probe1_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc) && (vy
      == vb)) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) && ((!(vy == vb))
      && (!(vz == vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r11_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc) && (vy
      == vb)) && (((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) == (va ==
      vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 12. Test the goal x ↔ a.

theorem r12_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc) && (vy ==
      vb)) = true := by
  exact ⟨true, false, false, true, false, false, true, false, by decide⟩

theorem r12_conclusion_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc) && (vy
      == vb)) && (!(vx == va))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r12_probe1_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc) && (vy
      == vb)) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) && ((!(vy == vb))
      && (!(vz == vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r12_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (!(vx == vy)) && (vz == vc) && (vy
      == vb)) && (((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) == (va ==
      vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 13. Remove the proper premise.

theorem r13_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && (vp || vq) && (vz == vc) && (vy == vb)) = true := by
  exact ⟨false, false, false, false, false, false, true, false, by decide⟩

theorem r13_conclusion_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vz == vc) && (vy == vb)) && (!(vx
      == va))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r13_probe1_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vz == vc) && (vy == vb)) && (((!(vx
      == vy)) && (!(vy == vz))) && ((!(vx == va)) && ((!(vy == vb)) && (!(vz ==
      vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r13_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vz == vc) && (vy == vb)) && (((vz
      == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) == (va == vb)) && (!(vx ==
      va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Round 14. Remove the middle premise.

theorem r14_premises_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    (((vx == vy) == (va == vb)) && (vp || vq) && (vz == vc)) = true := by
  exact ⟨false, false, false, false, false, false, true, false, by decide⟩

theorem r14_conclusion_witness : ∃ vx vy vz va vb vc vp vq : Bool,
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vz == vc)) && (!(vx == va))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r14_probe1_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vz == vc)) && (((!(vx == vy)) &&
      (!(vy == vz))) && ((!(vx == va)) && ((!(vy == vb)) && (!(vz == vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

theorem r14_probe2_excluded (vx vy vz va vb vc vp vq : Bool) :
    ((((vx == vy) == (va == vb)) && (vp || vq) && (vz == vc)) && (((vz == vc) && ((vy
      == vz) == (vb == vc))) && (((vx == vy) == (va == vb)) && (!(vx == va))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc vp vq; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vx va : Bool,
    ((vx == va)) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vx vy vz va vb vc : Bool,
    ((((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) && ((!(vy == vb)) && (!(vz ==
      vc)))))) = true := by
  exact ⟨true, false, true, false, true, false, by decide⟩

theorem p2_possible : ∃ vx vy vz va vb vc : Bool,
    ((!(((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) == (va == vb)) &&
      (!(vx == va)))))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vx vy vz va vb vc : Bool) :
    ((vx == va) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) && ((!(vy ==
      vb)) && (!(vz == vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc; decide +kernel)

theorem g_p2_possible : ∃ vx vy vz va vb vc : Bool,
    ((vx == va) && (!(((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) ==
      (va == vb)) && (!(vx == va)))))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vx vy vz va vb vc : Bool,
    ((!(((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) == (va == vb)) &&
      (!(vx == va))))) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx == va)) &&
      ((!(vy == vb)) && (!(vz == vc)))))) = true := by
  exact ⟨true, false, true, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vx vy vz va vb vc : Bool) :
    ((vx == va) && (!(((vz == vc) && ((vy == vz) == (vb == vc))) && (((vx == vy) ==
      (va == vb)) && (!(vx == va))))) && (((!(vx == vy)) && (!(vy == vz))) && ((!(vx
      == va)) && ((!(vy == vb)) && (!(vz == vc)))))) = false := by
  first
  | grind
  | (revert vx vy vz va vb vc; decide +kernel)

end Philosophy.Tests.Boolean.Becoming
