module

import Init

/-!
# Zhuangzi and Huizi · The happiness of fish

Must Huizi know which exceptions Zhuangzi allows?

Actual fish swim easily in swift water and feel joy. A joyless swift lookalike is always live
for Zhuangzi. Huizi may also consider calm scenes with joy, paired with either rule for calm
exceptions.

## Boolean variables

* `vx` — Zhuangzi actually admits an unhappy calm swimmer
* `vc` — Huizi allows a calm joyful scene
* `vz` — Huizi considers a version of Zhuangzi who rules out the calm exception
* `vm` — Huizi allows calm with the exception excluded
* `vn` — Huizi allows calm with the exception admitted
* `vk` — Huizi knows Zhuangzi lacks knowledge of felt joy here
* `vt` — Huizi considers a version of Zhuangzi who allows the exception

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* actual — `(x → t) ∧ (¬x → z)`
* scene — `c ↔ (m ∨ n)`
* support — `(m → z) ∧ (n → t)`
* judgment — `k ↔ ¬m`
* product — `(m ↔ (c ∧ z)) ∧ (n ↔ (c ∧ t))`
* river — `c`
* access — `(z ↔ ¬x) ∧ (t ↔ x)`

Initial goal G — `k ↔ x`

* P1 (allow) — `(x ∧ m) ∧ ¬k`
* P2 (forbid) — `c ∧ (¬t ∧ k)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.HappinessOfFish

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && ((vz == (!vx)) && (vt == vx))) = true := by
  exact ⟨false, true, true, true, false, false, false, by decide⟩

theorem r0_conclusion_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && ((vz == (!vx)) && (vt == vx))) && (!(vk == vx))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r0_probe1_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && ((vz == (!vx)) && (vt == vx))) && ((vx && vm) && (!vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r0_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && ((vz == (!vx)) && (vt == vx))) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 1. Set the permissive premise to x.

theorem r1_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && ((vz == (!vx)) && (vt == vx)) && vx) = true := by
  exact ⟨true, true, false, false, true, true, true, by decide⟩

theorem r1_conclusion_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && ((vz == (!vx)) && (vt == vx)) && vx) && (!(vk == vx))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r1_probe1_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && ((vz == (!vx)) && (vt == vx)) && vx) && ((vx && vm) && (!vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r1_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && ((vz == (!vx)) && (vt == vx)) && vx) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 2. Remove the access premise.

theorem r2_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && vx) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && vx) && (!(vk == vx))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r2_probe1_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && vx) && ((vx && vm) && (!vk))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r2_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && vx) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 3. Set the uncertainty premise to z.

theorem r3_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && vx && vz) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r3_conclusion_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && vx && vz) && (!(vk == vx))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r3_probe1_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && vx && vz) && ((vx && vm) && (!vk))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r3_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vc && vx && vz) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 4. Remove the river premise.

theorem r4_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vx && vz) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vx && vz) && (!(vk == vx))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r4_probe1_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vx && vz) && ((vx && vm) && (!vk))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r4_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vx && vz) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 5. Test the goal k ↔ ¬c.

theorem r5_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vx && vz) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r5_conclusion_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vx && vz) && (!(vk == (!vc)))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r5_original_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vx && vz) && (!(vk == vx))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r5_probe1_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vx && vz) && ((vx && vm) && (!vk))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r5_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && ((vm == (vc && vz)) && (vn == (vc && vt))) &&
      vx && vz) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 6. Remove the product premise.

theorem r6_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx && vz) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx && vz) && (!(vk == (!vc)))) = true := by
  exact ⟨true, true, true, false, true, true, true, by decide⟩

theorem r6_original_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx && vz) && (!(vk == vx))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r6_probe1_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx && vz) && ((vx && vm) && (!vk))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r6_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx && vz) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 7. Test the goal ¬c → k.

theorem r7_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx && vz) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r7_conclusion_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx && vz) && (!((!(!vc)) || vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r7_original_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx && vz) && (!(vk == vx))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r7_probe1_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx && vz) && ((vx && vm) && (!vk))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r7_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx && vz) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 8. Remove the uncertainty premise.

theorem r8_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r8_conclusion_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx) && (!((!(!vc)) || vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r8_original_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx) && (!(vk == vx))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r8_probe1_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx) && ((vx && vm) && (!vk))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r8_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && vx) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 9. Set the permissive premise to ¬x.

theorem r9_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx)) = true := by
  exact ⟨false, true, true, true, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx)) && (!((!(!vc)) || vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r9_original_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx)) && (!(vk == vx))) = true := by
  exact ⟨false, false, true, false, false, true, false, by decide⟩

theorem r9_probe1_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx)) && ((vx && vm) && (!vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r9_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx)) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 10. Set the river premise to c.

theorem r10_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc) = true := by
  exact ⟨false, true, true, true, false, false, false, by decide⟩

theorem r10_conclusion_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc) && (!((!(!vc)) || vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r10_original_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc) && (!(vk == vx))) = true := by
  exact ⟨false, true, true, false, true, true, true, by decide⟩

theorem r10_probe1_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc) && ((vx && vm) && (!vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r10_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 11. Test the goal ¬k.

theorem r11_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc) = true := by
  exact ⟨false, true, true, true, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc) && (!(!vk))) = true := by
  exact ⟨false, true, true, false, true, true, true, by decide⟩

theorem r11_original_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc) && (!(vk == vx))) = true := by
  exact ⟨false, true, true, false, true, true, true, by decide⟩

theorem r11_probe1_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc) && ((vx && vm) && (!vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r11_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 12. Set the shared premise to ¬t.

theorem r12_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && (!vt)) = true := by
  exact ⟨false, true, true, true, false, false, false, by decide⟩

theorem r12_conclusion_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && (!vt)) && (!(!vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r12_original_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && (!vt)) && (!(vk == vx))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r12_probe1_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && (!vt)) && ((vx && vm) &&
      (!vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r12_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && (!vt)) && (vc && ((!vt) &&
      vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 13. Set the shared premise to t.

theorem r13_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && vt) = true := by
  exact ⟨false, true, true, true, false, false, true, by decide⟩

theorem r13_conclusion_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && vt) && (!(!vk))) = true := by
  exact ⟨false, true, true, false, true, true, true, by decide⟩

theorem r13_original_witness : ∃ vx vc vz vm vn vk vt : Bool,
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && vt) && (!(vk == vx))) = true := by
  exact ⟨false, true, true, false, true, true, true, by decide⟩

theorem r13_probe1_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && vt) && ((vx && vm) && (!vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r13_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && vt) && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Round 14. Set the product premise to (c ∧ z) → m.

theorem r14_premises_witness : ∃ vx vc vz vm vn vk vt : Bool,
    ((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && vt && ((!(vc && vz)) || vm)) = true := by
  exact ⟨false, true, true, true, false, false, true, by decide⟩

theorem r14_conclusion_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && vt && ((!(vc && vz)) || vm))
      && (!(!vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r14_original_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && vt && ((!(vc && vz)) || vm))
      && (!(vk == vx))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r14_probe1_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && vt && ((!(vc && vz)) || vm))
      && ((vx && vm) && (!vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

theorem r14_probe2_excluded (vx vc vz vm vn vk vt : Bool) :
    (((((!vx) || vt) && ((!(!vx)) || vz)) && (vc == (vm || vn)) && (((!vm) || vz) &&
      ((!vn) || vt)) && (vk == (!vm)) && (!vx) && vc && vt && ((!(vc && vz)) || vm))
      && (vc && ((!vt) && vk))) = false := by
  first
  | grind
  | (revert vx vc vz vm vn vk vt; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vx vk : Bool,
    ((vk == vx)) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vx vm vk : Bool,
    (((vx && vm) && (!vk))) = true := by
  exact ⟨true, true, false, by decide⟩

theorem p2_possible : ∃ vc vk vt : Bool,
    ((!(vc && ((!vt) && vk)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vx vm vk : Bool) :
    ((vk == vx) && ((vx && vm) && (!vk))) = false := by
  first
  | grind
  | (revert vx vm vk; decide +kernel)

theorem g_p2_possible : ∃ vx vc vk vt : Bool,
    ((vk == vx) && (!(vc && ((!vt) && vk)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vx vc vm vk vt : Bool,
    ((!(vc && ((!vt) && vk))) && ((vx && vm) && (!vk))) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vx vc vm vk vt : Bool) :
    ((vk == vx) && (!(vc && ((!vt) && vk))) && ((vx && vm) && (!vk))) = false := by
  first
  | grind
  | (revert vx vc vm vk vt; decide +kernel)

end Philosophy.Tests.Boolean.HappinessOfFish
