module

import Init

/-!
# Parfit · Mere addition and the repugnant conclusion

Must one assessor excuse both additions?

Two assessors, two successive doublings. Excusing means denying strict loss. Rung verdicts
concern the reunited outcome after equalization. Overall loss requires both assessors to condemn
the endpoint. No interval or utility representation.

## Boolean variables

* `va` — first excuses addition one
* `vb` — second excuses addition one
* `vc` — first excuses addition two
* `vd` — second excuses addition two
* `ve` — first excuses rung one
* `vf` — second excuses rung one
* `vg` — first excuses rung two
* `vh` — second excuses rung two
* `vi` — first excuses endpoint
* `vj` — second excuses endpoint

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* one — `a ∨ b`
* two — `c ∨ d`
* transfer — `((a → e) ∧ (b → f)) ∧ ((c → g) ∧ (d → h))`

Initial goal G — `i ∨ j`

* P1 (allow) — `((a ∧ ¬b) ∧ (¬c ∧ d)) ∧ (¬i ∧ ¬j)`
* P2 (forbid) — `((a ∧ c) ∨ (b ∧ d)) ∧ (¬i ∧ ¬j)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.MereAddition

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh)))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh)))) && (!(vi || vj))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh)))) && (((va && (!vb)) && ((!vc) && vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r0_probe2_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh)))) && (((va && vc) || (vb && vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, false, false, by decide⟩

-- Round 1. Set the first premise to (e ∧ g) → i.

theorem r1_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi)) = true := by
  exact ⟨false, true, true, false, false, true, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi)) && (!(vi || vj))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi)) && (((va && (!vb)) && ((!vc) &&
      vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r1_probe2_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi)) && (((va && vc) || (vb && vd)) &&
      ((!vi) && (!vj)))) = true := by
  exact ⟨false, true, false, true, false, true, false, true, false, false, by decide⟩

-- Round 2. Set the second premise to (f ∧ h) → j.

theorem r2_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj)) = true := by
  exact ⟨false, true, true, false, false, true, true, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj)) && (!(vi
      || vj))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj)) && (((va
      && (!vb)) && ((!vc) && vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r2_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj)) && (((va
      && vc) || (vb && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 3. Set the split premise to a ∧ d.

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd)) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd)) && (!(vi || vj))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r3_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd)) && (((va && (!vb)) && ((!vc) && vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r3_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd)) && (((va && vc) || (vb && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 4. Set the dissent premise to ¬b ∧ ¬c.

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (!(vi || vj))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r4_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (((va && (!vb)) && ((!vc) && vd)) && ((!vi) &&
      (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r4_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (((va && vc) || (vb && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 5. Test the goal ¬i ∧ ¬j.

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (!((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, true, false, by decide⟩

theorem r5_original_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (!(vi || vj))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r5_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (((va && (!vb)) && ((!vc) && vd)) && ((!vi) &&
      (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r5_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (((va && vc) || (vb && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 6. Set the tight premise to ¬f ∧ ¬g.

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc)) && ((!vf) && (!vg))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc)) && ((!vf) && (!vg))) && (!((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, true, false, by decide⟩

theorem r6_original_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc)) && ((!vf) && (!vg))) && (!(vi || vj))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r6_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc)) && ((!vf) && (!vg))) && (((va && (!vb)) && ((!vc) &&
      vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r6_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc)) && ((!vf) && (!vg))) && (((va && vc) || (vb && vd)) &&
      ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 7. Test the goal (e ∧ h) ∧ (¬f ∧ ¬g).

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc)) && ((!vf) && (!vg))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r7_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc)) && ((!vf) && (!vg))) && (!((ve && vh) && ((!vf) &&
      (!vg))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r7_original_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc)) && ((!vf) && (!vg))) && (!(vi || vj))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r7_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc)) && ((!vf) && (!vg))) && (((va && (!vb)) && ((!vc) &&
      vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r7_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc)) && ((!vf) && (!vg))) && (((va && vc) || (vb && vd)) &&
      ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 8. Remove the tight premise.

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (!((ve && vh) && ((!vf) && (!vg))))) = true := by
  exact ⟨true, false, false, true, true, false, true, true, true, false, by decide⟩

theorem r8_original_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (!(vi || vj))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r8_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (((va && (!vb)) && ((!vc) && vd)) && ((!vi) &&
      (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r8_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((!vb) && (!vc))) && (((va && vc) || (vb && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 9. Remove the dissent premise.

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd)) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd)) && (!((ve && vh) && ((!vf) && (!vg))))) = true := by
  exact ⟨true, false, false, true, true, false, true, true, true, false, by decide⟩

theorem r9_original_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd)) && (!(vi || vj))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r9_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd)) && (((va && (!vb)) && ((!vc) && vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, false, false, by decide⟩

theorem r9_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd)) && (((va && vc) || (vb && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 10. Set the common premise to (a ∧ c) ∨ (b ∧ d).

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((va && vc) || (vb && vd))) = true := by
  exact ⟨true, false, true, true, true, false, true, true, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((va && vc) || (vb && vd))) && (!((ve && vh) && ((!vf) && (!vg))))) = true := by
  exact ⟨true, false, true, true, true, false, true, true, true, false, by decide⟩

theorem r10_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((va && vc) || (vb && vd))) && (!(vi || vj))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r10_probe1_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((va && vc) || (vb && vd))) && (((va && (!vb)) && ((!vc) && vd)) &&
      ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((va && vc) || (vb && vd))) && (((va && vc) || (vb && vd)) && ((!vi) &&
      (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 11. Test the goal i ∨ j.

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((va && vc) || (vb && vd))) = true := by
  exact ⟨true, false, true, true, true, false, true, true, true, false, by decide⟩

theorem r11_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((va && vc) || (vb && vd))) && (!(vi || vj))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r11_probe1_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((va && vc) || (vb && vd))) && (((va && (!vb)) && ((!vc) && vd)) &&
      ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && ((!(vf && vh)) || vj) && (va &&
      vd) && ((va && vc) || (vb && vd))) && (((va && vc) || (vb && vd)) && ((!vi) &&
      (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 12. Remove the second premise.

theorem r12_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vd) && ((va && vc) || (vb
      && vd))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, false, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vd) && ((va && vc) || (vb
      && vd))) && (!(vi || vj))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, false, false, by decide⟩

theorem r12_probe1_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vd) && ((va && vc) || (vb
      && vd))) && (((va && (!vb)) && ((!vc) && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r12_probe2_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vd) && ((va && vc) || (vb
      && vd))) && (((va && vc) || (vb && vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, false, false, by decide⟩

-- Round 13. Set the common premise to a ∧ c.

theorem r13_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vd) && (va && vc)) = true := by
  exact ⟨true, false, true, true, true, false, true, true, true, by decide⟩

theorem r13_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vd) && (va && vc)) &&
      (!(vi || vj))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r13_probe1_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vd) && (va && vc)) &&
      (((va && (!vb)) && ((!vc) && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r13_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vd) && (va && vc)) &&
      (((va && vc) || (vb && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 14. Remove the split premise.

theorem r14_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vc)) = true := by
  exact ⟨true, false, true, false, true, false, true, false, true, by decide⟩

theorem r14_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vc)) && (!(vi || vj))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r14_probe1_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vc)) && (((va && (!vb)) &&
      ((!vc) && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r14_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((va || vb) && (vc || vd) && ((((!va) || ve) && ((!vb) || vf)) && (((!vc) || vg)
      && ((!vd) || vh))) && ((!(ve && vg)) || vi) && (va && vc)) && (((va && vc) ||
      (vb && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vi vj : Bool,
    ((vi || vj)) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd vi vj : Bool,
    ((((va && (!vb)) && ((!vc) && vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem p2_possible : ∃ va vb vc vd vi vj : Bool,
    ((!(((va && vc) || (vb && vd)) && ((!vi) && (!vj))))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vc vd vi vj : Bool) :
    ((vi || vj) && (((va && (!vb)) && ((!vc) && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd vi vj; decide +kernel)

theorem g_p2_possible : ∃ va vb vc vd vi vj : Bool,
    ((vi || vj) && (!(((va && vc) || (vb && vd)) && ((!vi) && (!vj))))) = true := by
  exact ⟨false, false, false, false, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd vi vj : Bool,
    ((!(((va && vc) || (vb && vd)) && ((!vi) && (!vj)))) && (((va && (!vb)) && ((!vc)
      && vd)) && ((!vi) && (!vj)))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vc vd vi vj : Bool) :
    ((vi || vj) && (!(((va && vc) || (vb && vd)) && ((!vi) && (!vj)))) && (((va &&
      (!vb)) && ((!vc) && vd)) && ((!vi) && (!vj)))) = false := by
  first
  | grind
  | (revert va vb vc vd vi vj; decide +kernel)

end Philosophy.Tests.Boolean.MereAddition
