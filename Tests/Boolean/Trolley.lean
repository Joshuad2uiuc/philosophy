module

import Init

/-!
# Foot and Thomson · The trolley problem

Can two unauthorized routes to the same switch come apart?

A five-for-one loop switch with identical trolley outcomes. One route borrows a third party’s
nail file, the other coerces them. Each access act occurs only on its own hypothetical route.
Extra harms are nonfatal. Authorization concerns access alone.

## Boolean variables

* `vf` — file use authorized
* `vc` — coercion authorized
* `vs` — file use infringes a stringent interest
* `vt` — coercion infringes a stringent interest
* `vu` — file route permitted
* `vv` — coercive route permitted
* `vk` — role rule favors switching
* `vd` — intervener is driver

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* access — `¬f ∧ ¬c`
* file — `u ↔ f`
* force — `v ↔ c`
* role — `k ↔ d`

Initial goal G — `u ∧ ¬v`

* P1 (allow) — `((¬f ∧ ¬c) ∧ (¬s ∧ t)) ∧ (u ∧ ¬v)`
* P2 (forbid) — `(¬c ∧ t) ∧ v`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Trolley

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vf vc vu vv vk vd : Bool,
    (((!vf) && (!vc)) && (vu == vf) && (vv == vc) && (vk == vd)) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vf vc vu vv vk vd : Bool,
    ((((!vf) && (!vc)) && (vu == vf) && (vv == vc) && (vk == vd)) && (!(vu && (!vv)))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r0_probe1_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == vf) && (vv == vc) && (vk == vd)) && ((((!vf) &&
      (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r0_probe2_excluded (vf vc vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == vf) && (vv == vc) && (vk == vd)) && (((!vc) && vt) &&
      vv)) = false := by
  first
  | grind
  | (revert vf vc vt vu vv vk vd; decide +kernel)

-- Round 1. Set the weight premise to ¬s.

theorem r1_premises_witness : ∃ vf vc vs vu vv vk vd : Bool,
    (((!vf) && (!vc)) && (vu == vf) && (vv == vc) && (vk == vd) && (!vs)) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vf vc vs vu vv vk vd : Bool,
    ((((!vf) && (!vc)) && (vu == vf) && (vv == vc) && (vk == vd) && (!vs)) && (!(vu &&
      (!vv)))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r1_probe1_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == vf) && (vv == vc) && (vk == vd) && (!vs)) && ((((!vf)
      && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r1_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == vf) && (vv == vc) && (vk == vd) && (!vs)) && (((!vc)
      && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Round 2. Set the force premise to v ↔ (c ∨ ¬t).

theorem r2_premises_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (!vc)) && (vu == vf) && (vv == (vc || (!vt))) && (vk == vd) && (!vs)) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((((!vf) && (!vc)) && (vu == vf) && (vv == (vc || (!vt))) && (vk == vd) && (!vs))
      && (!(vu && (!vv)))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r2_probe1_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == vf) && (vv == (vc || (!vt))) && (vk == vd) && (!vs))
      && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r2_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == vf) && (vv == (vc || (!vt))) && (vk == vd) && (!vs))
      && (((!vc) && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Round 3. Set the weight premise to ¬s ∧ t.

theorem r3_premises_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (!vc)) && (vu == vf) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt)) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((((!vf) && (!vc)) && (vu == vf) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt)) && (!(vu && (!vv)))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r3_probe1_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == vf) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r3_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == vf) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt)) && (((!vc) && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Round 4. Set the file premise to u ↔ (f ∨ ¬s).

theorem r4_premises_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt)) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r4_conclusion_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt)) && (!(vu && (!vv)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r4_probe1_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r4_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt)) && (((!vc) && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Round 5. Test the goal u ∧ (¬v ∧ k).

theorem r5_premises_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt)) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt)) && (!(vu && ((!vv) && vk)))) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r5_original_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt)) && (!(vu && (!vv)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r5_probe1_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r5_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt)) && (((!vc) && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Round 6. Set the position premise to ¬d.

theorem r6_premises_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt) && (!vd)) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt) && (!vd)) && (!(vu && ((!vv) && vk)))) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r6_original_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt) && (!vd)) && (!(vu && (!vv)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r6_probe1_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt) && (!vd)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu &&
      (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r6_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt) && (!vd)) && (((!vc) && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Round 7. Test the goal (u ∧ ¬v) ∧ ¬k.

theorem r7_premises_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt) && (!vd)) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r7_conclusion_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt) && (!vd)) && (!((vu && (!vv)) && (!vk)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r7_original_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt) && (!vd)) && (!(vu && (!vv)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r7_probe1_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt) && (!vd)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu &&
      (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r7_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((((!vf) && (!vc)) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd)
      && ((!vs) && vt) && (!vd)) && (((!vc) && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Round 8. Set the access premise to ¬f.

theorem r8_premises_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt) && (!vd)) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt) && (!vd)) && (!((vu && (!vv)) && (!vk)))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r8_original_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt) && (!vd)) && (!(vu && (!vv)))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r8_probe1_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt) && (!vd)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r8_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt) && (!vd)) && (((!vc) && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Round 9. Test the goal (u ∧ (v ↔ c)) ∧ ¬k.

theorem r9_premises_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt) && (!vd)) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vf vc vs vt vu vv vk vd : Bool) :
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt) && (!vd)) && (!((vu && (vv == vc)) && (!vk)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r9_original_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt) && (!vd)) && (!(vu && (!vv)))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt) && (!vd)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r9_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && ((!vs)
      && vt) && (!vd)) && (((!vc) && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Round 10. Set the weight premise to t.

theorem r10_premises_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && vt &&
      (!vd)) = true := by
  exact ⟨false, false, true, true, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && vt &&
      (!vd)) && (!((vu && (vv == vc)) && (!vk)))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, by decide⟩

theorem r10_original_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && vt &&
      (!vd)) && (!(vu && (!vv)))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && vt &&
      (!vd)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, false, false, by decide⟩

theorem r10_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    (((!vf) && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && vt &&
      (!vd)) && (((!vc) && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Round 11. Set the access premise to f.

theorem r11_premises_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    (vf && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && vt &&
      (!vd)) = true := by
  exact ⟨true, false, false, true, true, false, false, false, by decide⟩

theorem r11_conclusion_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((vf && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && vt &&
      (!vd)) && (!((vu && (vv == vc)) && (!vk)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r11_original_witness : ∃ vf vc vs vt vu vv vk vd : Bool,
    ((vf && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && vt &&
      (!vd)) && (!(vu && (!vv)))) = true := by
  exact ⟨true, true, false, true, true, true, false, false, by decide⟩

theorem r11_probe1_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((vf && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && vt &&
      (!vd)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

theorem r11_probe2_excluded (vf vc vs vt vu vv vk vd : Bool) :
    ((vf && (vu == (vf || (!vs))) && (vv == (vc || (!vt))) && (vk == vd) && vt &&
      (!vd)) && (((!vc) && vt) && vv)) = false := by
  first
  | grind
  | (revert vf vc vs vt vu vv vk vd; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vu vv : Bool,
    ((vu && (!vv))) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_for_p1_possible : ∃ vf vc vs vt vu vv : Bool,
    (((((!vf) && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, by decide⟩

theorem p2_possible : ∃ vc vt vv : Bool,
    ((!(((!vc) && vt) && vv))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vf vc vs vt vu vv : Bool,
    ((vu && (!vv)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu && (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, by decide⟩

theorem g_p2_possible : ∃ vc vt vu vv : Bool,
    ((vu && (!vv)) && (!(((!vc) && vt) && vv))) = true := by
  exact ⟨false, false, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vf vc vs vt vu vv : Bool,
    ((!(((!vc) && vt) && vv)) && ((((!vf) && (!vc)) && ((!vs) && vt)) && (vu &&
      (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vf vc vs vt vu vv : Bool,
    ((vu && (!vv)) && (!(((!vc) && vt) && vv)) && ((((!vf) && (!vc)) && ((!vs) && vt))
      && (vu && (!vv)))) = true := by
  exact ⟨false, false, false, true, true, false, by decide⟩

end Philosophy.Tests.Boolean.Trolley
