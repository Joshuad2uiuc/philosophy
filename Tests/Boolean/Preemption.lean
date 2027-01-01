module

import Init

/-!
# Lewis · Counterfactual causation and preemption

Does reaching a tie give Billy influence on the break?

Suzy arrives at five and Billy actually arrives at nine. The comparison set always includes a
later arrival than five. It may reach five or four. Every arrival suffices immediately. A
distinct joint fracture at five is optional. Timing and manner are tested separately.

## Boolean variables

* `vt` — tie admitted
* `vo` — overtaking admitted
* `vp` — joint impact leaves a distinct pattern
* `vw` — single Billy impact differs from single Suzy impact
* `vd` — some admitted variation advances breaking
* `vm` — some admitted variation alters pattern
* `vv` — observer registers a pattern difference
* `vk` — observer resolves pattern differences

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* interval — `o → t`
* minimum — `d ↔ o`
* pattern — `m ↔ ((t ∧ p) ∨ (o ∧ w))`
* detection — `v ↔ (k ∧ m)`
* range — `¬t`

Initial goal G — `¬d ∧ ¬m`

* P1 (allow) — `(t ∧ ¬o) ∧ (m ∧ ¬d)`
* P2 (forbid) — `¬o ∧ d`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Preemption

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (!vt)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (!vt)) && (!((!vd) && (!vm)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r0_probe1_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (!vt)) && ((vt && (!vo)) && (vm && (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r0_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (!vt)) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 1. Set the range premise to t ∧ ¬o.

theorem r1_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && (!((!vd) && (!vm)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && ((vt && (!vo)) && (vm && (!vd)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r1_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 2. Test the goal ¬d.

theorem r2_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r2_conclusion_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && (!(!vd))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r2_original_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && (!((!vd) && (!vm)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && ((vt && (!vo)) && (vm && (!vd)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r2_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 3. Test the goal m ∧ ¬d.

theorem r3_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && (!(vm && (!vd)))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r3_original_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && (!((!vd) && (!vm)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r3_probe1_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && ((vt && (!vo)) && (vm && (!vd)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r3_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo))) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 4. Set the material premise to p.

theorem r4_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r4_conclusion_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp) && (!(vm && (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r4_original_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp) && (!((!vd) && (!vm)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r4_probe1_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp) && ((vt && (!vo)) && (vm && (!vd)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r4_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 5. Test the goal v ∧ ¬d.

theorem r5_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp) && (!(vv && (!vd)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r5_original_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp) && (!((!vd) && (!vm)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r5_probe1_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp) && ((vt && (!vo)) && (vm && (!vd)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r5_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 6. Set the resolution premise to k.

theorem r6_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp && vk) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r6_conclusion_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp && vk) && (!(vv && (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r6_original_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp && vk) && (!((!vd) && (!vm)))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r6_probe1_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp && vk) && ((vt && (!vo)) && (vm && (!vd)))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r6_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && vp && vk) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 7. Set the range premise to o.

theorem r7_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && vp && vk) = true := by
  exact ⟨true, true, true, false, true, true, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && vp && vk) && (!(vv && (!vd)))) = true := by
  exact ⟨true, true, true, false, true, true, true, true, by decide⟩

theorem r7_original_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && vp && vk) && (!((!vd) && (!vm)))) = true := by
  exact ⟨true, true, true, false, true, true, true, true, by decide⟩

theorem r7_probe1_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && vp && vk) && ((vt && (!vo)) && (vm && (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r7_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && vp && vk) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 8. Test the goal d ∧ v.

theorem r8_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && vp && vk) = true := by
  exact ⟨true, true, true, false, true, true, true, true, by decide⟩

theorem r8_conclusion_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && vp && vk) && (!(vd && vv))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r8_original_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && vp && vk) && (!((!vd) && (!vm)))) = true := by
  exact ⟨true, true, true, false, true, true, true, true, by decide⟩

theorem r8_probe1_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && vp && vk) && ((vt && (!vo)) && (vm && (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r8_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && vp && vk) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 9. Set the material premise to ¬p.

theorem r9_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && (!vp) && vk) = true := by
  exact ⟨true, true, false, false, true, false, false, true, by decide⟩

theorem r9_conclusion_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && (!vp) && vk) && (!(vd && vv))) = true := by
  exact ⟨true, true, false, false, true, false, false, true, by decide⟩

theorem r9_original_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && (!vp) && vk) && (!((!vd) && (!vm)))) = true := by
  exact ⟨true, true, false, false, true, false, false, true, by decide⟩

theorem r9_probe1_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && (!vp) && vk) && ((vt && (!vo)) && (vm && (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r9_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && (!vp) && vk) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 10. Set the angle premise to w.

theorem r10_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && (!vp) && vk && vw) = true := by
  exact ⟨true, true, false, true, true, true, true, true, by decide⟩

theorem r10_conclusion_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && (!vp) && vk && vw) && (!(vd && vv))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r10_original_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && (!vp) && vk && vw) && (!((!vd) && (!vm)))) = true := by
  exact ⟨true, true, false, true, true, true, true, true, by decide⟩

theorem r10_probe1_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && (!vp) && vk && vw) && ((vt && (!vo)) && (vm && (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r10_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && vo && (!vp) && vk && vw) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 11. Set the range premise to t ∧ ¬o.

theorem r11_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && (!vp) && vk && vw) = true := by
  exact ⟨true, false, false, true, false, false, false, true, by decide⟩

theorem r11_conclusion_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && (!vp) && vk && vw) && (!(vd && vv))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, by decide⟩

theorem r11_original_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && (!vp) && vk && vw) && (!((!vd) && (!vm)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r11_probe1_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && (!vp) && vk && vw) && ((vt && (!vo)) && (vm &&
      (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r11_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && (!vp) && vk && vw) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Round 12. Test the goal (¬d ∧ ¬m) ∧ ¬v.

theorem r12_premises_witness : ∃ vt vo vp vw vd vm vv vk : Bool,
    (((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && (!vp) && vk && vw) = true := by
  exact ⟨true, false, false, true, false, false, false, true, by decide⟩

theorem r12_conclusion_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && (!vp) && vk && vw) && (!(((!vd) && (!vm)) &&
      (!vv)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r12_original_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && (!vp) && vk && vw) && (!((!vd) && (!vm)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r12_probe1_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && (!vp) && vk && vw) && ((vt && (!vo)) && (vm &&
      (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

theorem r12_probe2_excluded (vt vo vp vw vd vm vv vk : Bool) :
    ((((!vo) || vt) && (vd == vo) && (vm == ((vt && vp) || (vo && vw))) && (vv == (vk
      && vm)) && (vt && (!vo)) && (!vp) && vk && vw) && ((!vo) && vd)) = false := by
  first
  | grind
  | (revert vt vo vp vw vd vm vv vk; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vd vm : Bool,
    (((!vd) && (!vm))) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vt vo vd vm : Bool,
    (((vt && (!vo)) && (vm && (!vd)))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem p2_possible : ∃ vo vd : Bool,
    ((!((!vo) && vd))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_impossible (vt vo vd vm : Bool) :
    (((!vd) && (!vm)) && ((vt && (!vo)) && (vm && (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vd vm; decide +kernel)

theorem g_p2_possible : ∃ vo vd vm : Bool,
    (((!vd) && (!vm)) && (!((!vo) && vd))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vt vo vd vm : Bool,
    ((!((!vo) && vd)) && ((vt && (!vo)) && (vm && (!vd)))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vt vo vd vm : Bool) :
    (((!vd) && (!vm)) && (!((!vo) && vd)) && ((vt && (!vo)) && (vm && (!vd)))) = false := by
  first
  | grind
  | (revert vt vo vd vm; decide +kernel)

end Philosophy.Tests.Boolean.Preemption
