module

import Init

/-!
# Chalmers · Philosophical zombies

Can an independently fixed physical vocabulary screen for experience?

Compare two minimal role duplicates at a fixed location with one fixed secondary phenomenal
question. Test bits record differences between fillers under two prespecified physical
predicates. This pair cannot establish global constitution.

## Boolean variables

* `vf` — the raw fillers are identical
* `vq` — phenomenal verdicts agree
* `vx` — first physical predicate distinguishes
* `vy` — second physical predicate distinguishes
* `vt` — an extra diagnostic distinguishes
* `vi` — extra diagnostic was chosen before observing experience
* `vz` — the pair includes the actual world

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* sound — `(f → (¬x ∧ (¬y ∧ ¬t)))`
* fix — `(f → q)`

Initial goal G — `(¬x → q)`

* P1 (allow) — `¬f ∧ ¬q ∧ ¬x ∧ ¬y ∧ z`
* P2 (forbid) — `f ∧ z ∧ ¬q`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Zombies

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vf vq vx vy vt : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq)) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vf vq vx vy vt : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq)) && (!((!(!vx)) || vq))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq)) && (((((!vf) && (!vq))
      && (!vx)) && (!vy)) && vz)) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r0_probe2_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq)) && ((vf && vz) &&
      (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

-- Round 1. Test the goal ((¬x ∧ ¬y) → q).

theorem r1_premises_witness : ∃ vf vq vx vy vt : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq)) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vf vq vx vy vt : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq)) && (!((!((!vx) &&
      (!vy))) || vq))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r1_original_witness : ∃ vf vq vx vy vt : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq)) && (!((!(!vx)) || vq))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq)) && (((((!vf) && (!vq))
      && (!vx)) && (!vy)) && vz)) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r1_probe2_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq)) && ((vf && vz) &&
      (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

-- Round 2. Set the local premise to z.

theorem r2_premises_witness : ∃ vf vq vx vy vt vz : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz) && (!((!((!vx) &&
      (!vy))) || vq))) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r2_original_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz) && (!((!(!vx)) ||
      vq))) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r2_probe1_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz) && (((((!vf) &&
      (!vq)) && (!vx)) && (!vy)) && vz)) = true := by
  exact ⟨false, false, false, false, false, true, by decide⟩

theorem r2_probe2_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz) && ((vf && vz) &&
      (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

-- Round 3. Set the coverage premise to ((¬x ∧ ¬y) → f).

theorem r3_premises_witness : ∃ vf vq vx vy vt vz : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      (!vy))) || vf)) = true := by
  exact ⟨true, true, false, false, false, true, by decide⟩

theorem r3_conclusion_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      (!vy))) || vf)) && (!((!((!vx) && (!vy))) || vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

theorem r3_original_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      (!vy))) || vf)) && (!((!(!vx)) || vq))) = true := by
  exact ⟨false, false, false, true, false, true, by decide⟩

theorem r3_probe1_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      (!vy))) || vf)) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) && vz)) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

theorem r3_probe2_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      (!vy))) || vf)) && ((vf && vz) && (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

-- Round 4. Test the goal ((¬x ∧ ¬y) ↔ q).

theorem r4_premises_witness : ∃ vf vq vx vy vt vz : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      (!vy))) || vf)) = true := by
  exact ⟨true, true, false, false, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      (!vy))) || vf)) && (!(((!vx) && (!vy)) == vq))) = true := by
  exact ⟨false, true, true, false, false, true, by decide⟩

theorem r4_original_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      (!vy))) || vf)) && (!((!(!vx)) || vq))) = true := by
  exact ⟨false, false, false, true, false, true, by decide⟩

theorem r4_probe1_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      (!vy))) || vf)) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) && vz)) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

theorem r4_probe2_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      (!vy))) || vf)) && ((vf && vz) && (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

-- Round 5. Set the coverage premise to ((¬x ∧ (¬y ∧ ¬t)) → f).

theorem r5_premises_witness : ∃ vf vq vx vy vt vz : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) = true := by
  exact ⟨true, true, false, false, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && (!(((!vx) && (!vy)) == vq))) = true := by
  exact ⟨false, true, true, false, false, true, by decide⟩

theorem r5_original_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && (!((!(!vx)) || vq))) = true := by
  exact ⟨false, false, false, true, false, true, by decide⟩

theorem r5_probe1_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) && vz)) = true := by
  exact ⟨false, false, false, false, true, true, by decide⟩

theorem r5_probe2_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && ((vf && vz) && (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

-- Round 6. Test the goal ((¬x ∧ (¬y ∧ ¬t)) → q).

theorem r6_premises_witness : ∃ vf vq vx vy vt vz : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) = true := by
  exact ⟨true, true, false, false, false, true, by decide⟩

theorem r6_conclusion_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && (!((!((!vx) && ((!vy) && (!vt)))) || vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

theorem r6_original_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && (!((!(!vx)) || vq))) = true := by
  exact ⟨false, false, false, true, false, true, by decide⟩

theorem r6_probe1_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) && vz)) = true := by
  exact ⟨false, false, false, false, true, true, by decide⟩

theorem r6_probe2_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && ((vf && vz) && (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

-- Round 7. Test the goal ((¬x ∧ (¬y ∧ ¬(i ∧ t))) → q).

theorem r7_premises_witness : ∃ vf vq vx vy vt vz : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) = true := by
  exact ⟨true, true, false, false, false, true, by decide⟩

theorem r7_conclusion_witness : ∃ vf vq vx vy vt vi vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && (!((!((!vx) && ((!vy) && (!(vi && vt))))) || vq))) = true := by
  exact ⟨false, false, false, false, true, false, true, by decide⟩

theorem r7_original_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && (!((!(!vx)) || vq))) = true := by
  exact ⟨false, false, false, true, false, true, by decide⟩

theorem r7_probe1_witness : ∃ vf vq vx vy vt vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) && vz)) = true := by
  exact ⟨false, false, false, false, true, true, by decide⟩

theorem r7_probe2_excluded (vf vq vx vy vt vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf)) && ((vf && vz) && (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vz; decide +kernel)

-- Round 8. Set the registration premise to i.

theorem r8_premises_witness : ∃ vf vq vx vy vt vi vz : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem r8_conclusion_excluded (vf vq vx vy vt vi vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && (!((!((!vx) && ((!vy) && (!(vi && vt))))) ||
      vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vi vz; decide +kernel)

theorem r8_original_witness : ∃ vf vq vx vy vt vi vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && (!((!(!vx)) || vq))) = true := by
  exact ⟨false, false, false, true, false, true, true, by decide⟩

theorem r8_probe1_witness : ∃ vf vq vx vy vt vi vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) &&
      vz)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r8_probe2_excluded (vf vq vx vy vt vi vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && vz && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && ((vf && vz) && (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vi vz; decide +kernel)

-- Round 9. Remove the local premise.

theorem r9_premises_witness : ∃ vf vq vx vy vt vi : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && ((!((!vx) && ((!vy) &&
      (!vt)))) || vf) && vi) = true := by
  exact ⟨true, true, false, false, false, true, by decide⟩

theorem r9_conclusion_excluded (vf vq vx vy vt vi : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && ((!((!vx) && ((!vy)
      && (!vt)))) || vf) && vi) && (!((!((!vx) && ((!vy) && (!(vi && vt))))) || vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vi; decide +kernel)

theorem r9_original_witness : ∃ vf vq vx vy vt vi : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && ((!((!vx) && ((!vy)
      && (!vt)))) || vf) && vi) && (!((!(!vx)) || vq))) = true := by
  exact ⟨false, false, false, true, false, true, by decide⟩

theorem r9_probe1_witness : ∃ vf vq vx vy vt vi vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && ((!((!vx) && ((!vy)
      && (!vt)))) || vf) && vi) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) && vz)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r9_probe2_excluded (vf vq vx vy vt vi vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!vf) || vq) && ((!((!vx) && ((!vy)
      && (!vt)))) || vf) && vi) && ((vf && vz) && (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vi vz; decide +kernel)

-- Round 10. Set the fix premise to ((z ∧ f) → q).

theorem r10_premises_witness : ∃ vf vq vx vy vt vi vz : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!(vz && vf)) || vq) && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) = true := by
  exact ⟨true, false, false, false, false, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ vf vq vx vy vt vi vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!(vz && vf)) || vq) && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && (!((!((!vx) && ((!vy) && (!(vi && vt))))) ||
      vq))) = true := by
  exact ⟨true, false, false, false, false, true, false, by decide⟩

theorem r10_original_witness : ∃ vf vq vx vy vt vi vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!(vz && vf)) || vq) && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && (!((!(!vx)) || vq))) = true := by
  exact ⟨true, false, false, false, false, true, false, by decide⟩

theorem r10_probe1_witness : ∃ vf vq vx vy vt vi vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!(vz && vf)) || vq) && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) &&
      vz)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r10_probe2_excluded (vf vq vx vy vt vi vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!(vz && vf)) || vq) && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && ((vf && vz) && (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vi vz; decide +kernel)

-- Round 11. Test the goal ((z ∧ (¬x ∧ (¬y ∧ ¬(i ∧ t)))) → q).

theorem r11_premises_witness : ∃ vf vq vx vy vt vi vz : Bool,
    (((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!(vz && vf)) || vq) && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) = true := by
  exact ⟨true, false, false, false, false, true, false, by decide⟩

theorem r11_conclusion_excluded (vf vq vx vy vt vi vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!(vz && vf)) || vq) && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && (!((!(vz && ((!vx) && ((!vy) && (!(vi &&
      vt)))))) || vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vi vz; decide +kernel)

theorem r11_original_witness : ∃ vf vq vx vy vt vi vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!(vz && vf)) || vq) && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && (!((!(!vx)) || vq))) = true := by
  exact ⟨true, false, false, false, false, true, false, by decide⟩

theorem r11_probe1_witness : ∃ vf vq vx vy vt vi vz : Bool,
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!(vz && vf)) || vq) && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) &&
      vz)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r11_probe2_excluded (vf vq vx vy vt vi vz : Bool) :
    ((((!vf) || ((!vx) && ((!vy) && (!vt)))) && ((!(vz && vf)) || vq) && ((!((!vx) &&
      ((!vy) && (!vt)))) || vf) && vi) && ((vf && vz) && (!vq))) = false := by
  first
  | grind
  | (revert vf vq vx vy vt vi vz; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vq vx : Bool,
    (((!(!vx)) || vq)) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_for_p1_possible : ∃ vf vq vx vy vz : Bool,
    ((((((!vf) && (!vq)) && (!vx)) && (!vy)) && vz)) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem p2_possible : ∃ vf vq vz : Bool,
    ((!((vf && vz) && (!vq)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vf vq vx vy vz : Bool) :
    (((!(!vx)) || vq) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) && vz)) = false := by
  first
  | grind
  | (revert vf vq vx vy vz; decide +kernel)

theorem g_p2_possible : ∃ vf vq vx vz : Bool,
    (((!(!vx)) || vq) && (!((vf && vz) && (!vq)))) = true := by
  exact ⟨false, true, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vf vq vx vy vz : Bool,
    ((!((vf && vz) && (!vq))) && (((((!vf) && (!vq)) && (!vx)) && (!vy)) && vz)) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vf vq vx vy vz : Bool) :
    (((!(!vx)) || vq) && (!((vf && vz) && (!vq))) && (((((!vf) && (!vq)) && (!vx)) &&
      (!vy)) && vz)) = false := by
  first
  | grind
  | (revert vf vq vx vy vz; decide +kernel)

end Philosophy.Tests.Boolean.Zombies
