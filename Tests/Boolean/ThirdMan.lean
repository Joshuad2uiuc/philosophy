module

import Init

/-!
# Plato · The Third Man regress

How far does one good branch sustain the Third Man?

The first Form already explains A and B. Two prospective surveys pair A with that Form. A
further cumulative successor includes both particulars and all earlier Forms along its own
route. This bounds the test at two additional surveys.

## Boolean variables

* `ve` — first Form qualifies for survey
* `vl` — left survey properly joins A and first Form
* `vr` — right survey properly joins A and first Form
* `vb` — left candidate includes B
* `vc` — right candidate includes B
* `vx` — left route has a further cumulative successor
* `vy` — right route has a further cumulative successor

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* mode — `e`
* survey — `((l ↔ e) ∧ (r ↔ e))`
* pedigree — `((x → (l ∧ b)) ∧ (y → (r ∧ c)))`
* retention — `((l → b) ∧ (r → c))`

Initial goal G — `((l ∧ b) ∨ (r ∧ c))`

* P1 (allow) — `e ∧ l ∧ r ∧ b ∧ ¬c ∧ x`
* P2 (forbid) — `(x ∧ ¬b) ∨ (y ∧ ¬c)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ThirdMan

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && (((!vl) || vb) && ((!vr) || vc))) = true := by
  exact ⟨true, true, true, true, true, false, false, by decide⟩

theorem r0_conclusion_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && (((!vl) || vb) && ((!vr) || vc))) && (!((vl && vb) || (vr && vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r0_probe1_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && (((!vl) || vb) && ((!vr) || vc))) && (((((ve && vl) && vr) && vb) &&
      (!vc)) && vx)) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r0_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && (((!vl) || vb) && ((!vr) || vc))) && ((vx && (!vb)) || (vy && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 1. Remove the retention premise.

theorem r1_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc)))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc)))) && (!((vl && vb) || (vr && vc)))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r1_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc)))) && (((((ve && vl) && vr) && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r1_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc)))) && ((vx && (!vb)) || (vy && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 2. Set the handoff premise to (e → (b ∨ c)).

theorem r2_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r2_conclusion_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc))) && (!((vl && vb) || (vr && vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r2_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc))) && (((((ve && vl) && vr) && vb) && (!vc)) &&
      vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r2_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc))) && ((vx && (!vb)) || (vy && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 3. Test the goal ((l → b) ∧ (r → c)).

theorem r3_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc))) && (!(((!vl) || vb) && ((!vr) || vc)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r3_original_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc))) && (!((vl && vb) || (vr && vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r3_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc))) && (((((ve && vl) && vr) && vb) && (!vc)) &&
      vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r3_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc))) && ((vx && (!vb)) || (vy && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 4. Set the split premise to ¬(b ∧ c).

theorem r4_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc))) && (!(((!vl) || vb) && ((!vr)
      || vc)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r4_original_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc))) && (!((vl && vb) || (vr &&
      vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r4_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc))) && (((((ve && vl) && vr) && vb)
      && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r4_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc))) && ((vx && (!vb)) || (vy &&
      (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 5. Test the goal (x ∨ y).

theorem r5_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc))) && (!(vx || vy))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r5_original_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc))) && (!((vl && vb) || (vr &&
      vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r5_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc))) && (((((ve && vl) && vr) && vb)
      && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r5_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc))) && ((vx && (!vb)) || (vy &&
      (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 6. Set the extension premise to (l → (b → x)).

theorem r6_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc)) && ((!vl) || ((!vb) || vx))) = true := by
  exact ⟨true, true, true, false, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc)) && ((!vl) || ((!vb) || vx))) &&
      (!(vx || vy))) = true := by
  exact ⟨true, true, true, false, true, false, false, by decide⟩

theorem r6_original_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc)) && ((!vl) || ((!vb) || vx))) &&
      (!((vl && vb) || (vr && vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r6_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc)) && ((!vl) || ((!vb) || vx))) &&
      (((((ve && vl) && vr) && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r6_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc)) && ((!vl) || ((!vb) || vx))) &&
      ((vx && (!vb)) || (vy && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 7. Set the extension premise to ((l → (b → x)) ∧ (r → (c → y))).

theorem r7_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) &&
      ((!vr) || ((!vc) || vy)))) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r7_conclusion_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) &&
      ((!vr) || ((!vc) || vy)))) && (!(vx || vy))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r7_original_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) &&
      ((!vr) || ((!vc) || vy)))) && (!((vl && vb) || (vr && vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r7_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) &&
      ((!vr) || ((!vc) || vy)))) && (((((ve && vl) && vr) && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r7_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl == ve) && (vr == ve)) && (((!vx) || (vl && vb)) && ((!vy) || (vr &&
      vc))) && ((!ve) || (vb || vc)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) &&
      ((!vr) || ((!vc) || vy)))) && ((vx && (!vb)) || (vy && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 8. Set the survey premise to ((l ∨ r) ↔ e).

theorem r8_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      ((!ve) || (vb || vc)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) && ((!vr) ||
      ((!vc) || vy)))) = true := by
  exact ⟨true, false, true, true, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      ((!ve) || (vb || vc)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) && ((!vr) ||
      ((!vc) || vy)))) && (!(vx || vy))) = true := by
  exact ⟨true, false, true, true, false, false, false, by decide⟩

theorem r8_original_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      ((!ve) || (vb || vc)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) && ((!vr) ||
      ((!vc) || vy)))) && (!((vl && vb) || (vr && vc)))) = true := by
  exact ⟨true, false, true, true, false, false, false, by decide⟩

theorem r8_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      ((!ve) || (vb || vc)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) && ((!vr) ||
      ((!vc) || vy)))) && (((((ve && vl) && vr) && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r8_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      ((!ve) || (vb || vc)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) && ((!vr) ||
      ((!vc) || vy)))) && ((vx && (!vb)) || (vy && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 9. Set the handoff premise to ((b → l) ∧ (c → r)).

theorem r9_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy)))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy)))) && (!(vx || vy))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem r9_original_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy)))) && (!((vl && vb) || (vr && vc)))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem r9_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy)))) && (((((ve && vl) && vr) && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r9_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy)))) && ((vx && (!vb)) || (vy && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 10. Set the supply premise to (e → (b ∨ c)).

theorem r10_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) = true := by
  exact ⟨true, true, false, true, false, true, false, by decide⟩

theorem r10_conclusion_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && (!(vx || vy))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r10_original_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && (!((vl && vb) || (vr
      && vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r10_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && (((((ve && vl) && vr)
      && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r10_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((ve && ((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && ((vx && (!vb)) || (vy
      && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 11. Remove the mode premise.

theorem r11_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) && (((!vb)
      || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) && ((!vr)
      || ((!vc) || vy))) && ((!ve) || (vb || vc))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && (!(vx || vy))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r11_original_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && (!((vl && vb) || (vr
      && vc)))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r11_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && (((((ve && vl) && vr)
      && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r11_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && ((vx && (!vb)) || (vy
      && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Round 12. Test the goal ((x ∨ y) ↔ e).

theorem r12_premises_witness : ∃ ve vl vr vb vc vx vy : Bool,
    (((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) && (((!vb)
      || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx)) && ((!vr)
      || ((!vc) || vy))) && ((!ve) || (vb || vc))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r12_conclusion_excluded (ve vl vr vb vc vx vy : Bool) :
    ((((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && (!((vx || vy) == ve))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

theorem r12_original_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && (!((vl && vb) || (vr
      && vc)))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem r12_probe1_witness : ∃ ve vl vr vb vc vx vy : Bool,
    ((((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && (((((ve && vl) && vr)
      && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r12_probe2_excluded (ve vl vr vb vc vx vy : Bool) :
    ((((vl || vr) == ve) && (((!vx) || (vl && vb)) && ((!vy) || (vr && vc))) &&
      (((!vb) || vl) && ((!vc) || vr)) && (!(vb && vc)) && (((!vl) || ((!vb) || vx))
      && ((!vr) || ((!vc) || vy))) && ((!ve) || (vb || vc))) && ((vx && (!vb)) || (vy
      && (!vc)))) = false := by
  first
  | grind
  | (revert ve vl vr vb vc vx vy; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vl vr vb vc : Bool,
    (((vl && vb) || (vr && vc))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem p1_for_p1_possible : ∃ ve vl vr vb vc vx : Bool,
    ((((((ve && vl) && vr) && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

theorem p2_possible : ∃ vb vc vx vy : Bool,
    ((!((vx && (!vb)) || (vy && (!vc))))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ ve vl vr vb vc vx : Bool,
    (((vl && vb) || (vr && vc)) && (((((ve && vl) && vr) && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

theorem g_p2_possible : ∃ vl vr vb vc vx vy : Bool,
    (((vl && vb) || (vr && vc)) && (!((vx && (!vb)) || (vy && (!vc))))) = true := by
  exact ⟨true, false, true, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ ve vl vr vb vc vx vy : Bool,
    ((!((vx && (!vb)) || (vy && (!vc)))) && (((((ve && vl) && vr) && vb) && (!vc)) &&
      vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ ve vl vr vb vc vx vy : Bool,
    (((vl && vb) || (vr && vc)) && (!((vx && (!vb)) || (vy && (!vc)))) && (((((ve &&
      vl) && vr) && vb) && (!vc)) && vx)) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

end Philosophy.Tests.Boolean.ThirdMan
