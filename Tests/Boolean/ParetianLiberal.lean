module

import Init

/-!
# Sen · The impossibility of a Paretian liberal

Can shrinking the menu rescue efficient private choice?

Defection earns one and the other's cooperation earns two. DD is always available and a pure
equilibrium under feasible unilateral moves. Compare the full game with deletion of CC or DC or
both. CD stays. Test only two specified social powers.

## Boolean variables

* `va` — mutual cooperation CC is feasible
* `vx` — first alone defects DC is feasible
* `vu` — both retain free choice of either bit against each of the other's actions
* `ve` — DD is Pareto efficient on the menu
* `vf` — first move DC over CC has social authority
* `vs` — second move DD over DC has social authority
* `vp` — unanimity is enforced
* `vc` — the three specified comparisons close a cycle

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* choice — `u ↔ (a ∧ x)`
* efficient — `e ↔ ¬a`
* cycle — `c ↔ (a ∧ (x ∧ (f ∧ (s ∧ p))))`
* social — `p`
* full — `u`

Initial goal G — `c`

* P1 (allow) — `(u ∧ ¬e) ∧ (¬c ∧ p)`
* P2 (forbid) — `(u ∧ p) ∧ (f ∧ (s ∧ ¬c))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ParetianLiberal

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vu) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu) && (!vc)) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r0_probe1_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu) && ((vu && (!ve)) && ((!vc) && vp))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r0_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 1. Set the first premise to f.

theorem r1_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vu && vf) = true := by
  exact ⟨true, true, true, false, true, false, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu && vf) && (!vc)) = true := by
  exact ⟨true, true, true, false, true, false, true, false, by decide⟩

theorem r1_probe1_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu && vf) && ((vu && (!ve)) && ((!vc) && vp))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, by decide⟩

theorem r1_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu && vf) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 2. Set the second premise to s.

theorem r2_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vu && vf && vs) = true := by
  exact ⟨true, true, true, false, true, true, true, true, by decide⟩

theorem r2_conclusion_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu && vf && vs) && (!vc)) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r2_probe1_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu && vf && vs) && ((vu && (!ve)) && ((!vc) && vp))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r2_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu && vf && vs) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 3. Test the goal ¬e.

theorem r3_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vu && vf && vs) = true := by
  exact ⟨true, true, true, false, true, true, true, true, by decide⟩

theorem r3_conclusion_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu && vf && vs) && (!(!ve))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r3_original_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu && vf && vs) && (!vc)) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r3_probe1_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu && vf && vs) && ((vu && (!ve)) && ((!vc) && vp))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r3_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vu && vf && vs) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 4. Remove the full premise.

theorem r4_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vf && vs) = true := by
  exact ⟨true, false, false, false, true, true, true, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs) && (!(!ve))) = true := by
  exact ⟨false, false, false, true, true, true, true, false, by decide⟩

theorem r4_original_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs) && (!vc)) = true := by
  exact ⟨true, false, false, false, true, true, true, false, by decide⟩

theorem r4_probe1_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs) && ((vu && (!ve)) && ((!vc) && vp))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r4_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 5. Test the goal ¬c → e.

theorem r5_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vf && vs) = true := by
  exact ⟨true, false, false, false, true, true, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs) && (!((!(!vc)) || ve))) = true := by
  exact ⟨true, false, false, false, true, true, true, false, by decide⟩

theorem r5_original_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs) && (!vc)) = true := by
  exact ⟨true, false, false, false, true, true, true, false, by decide⟩

theorem r5_probe1_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs) && ((vu && (!ve)) && ((!vc) && vp))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r5_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 6. Set the midpoint premise to x.

theorem r6_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vf && vs && vx) = true := by
  exact ⟨false, true, false, true, true, true, true, false, by decide⟩

theorem r6_conclusion_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs && vx) && (!((!(!vc)) || ve))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r6_original_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs && vx) && (!vc)) = true := by
  exact ⟨false, true, false, true, true, true, true, false, by decide⟩

theorem r6_probe1_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs && vx) && ((vu && (!ve)) && ((!vc) && vp))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r6_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs && vx) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 7. Test the goal e → u.

theorem r7_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vf && vs && vx) = true := by
  exact ⟨false, true, false, true, true, true, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs && vx) && (!((!ve) || vu))) = true := by
  exact ⟨false, true, false, true, true, true, true, false, by decide⟩

theorem r7_original_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs && vx) && (!vc)) = true := by
  exact ⟨false, true, false, true, true, true, true, false, by decide⟩

theorem r7_probe1_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs && vx) && ((vu && (!ve)) && ((!vc) && vp))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r7_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vf && vs && vx) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 8. Remove the first premise.

theorem r8_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vs && vx) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs && vx) && (!((!ve) || vu))) = true := by
  exact ⟨false, true, false, true, false, true, true, false, by decide⟩

theorem r8_original_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs && vx) && (!vc)) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r8_probe1_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs && vx) && ((vu && (!ve)) && ((!vc) && vp))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r8_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs && vx) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 9. Test the goal ¬c → e.

theorem r9_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vs && vx) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs && vx) && (!((!(!vc)) || ve))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r9_original_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs && vx) && (!vc)) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r9_probe1_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs && vx) && ((vu && (!ve)) && ((!vc) && vp))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r9_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs && vx) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 10. Remove the midpoint premise.

theorem r10_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vs) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs) && (!((!(!vc)) || ve))) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r10_original_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs) && (!vc)) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r10_probe1_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs) && ((vu && (!ve)) && ((!vc) && vp))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r10_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 11. Test the goal u → ¬e.

theorem r11_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vp && vs) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r11_conclusion_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs) && (!((!vu) || (!ve)))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r11_original_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs) && (!vc)) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r11_probe1_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs) && ((vu && (!ve)) && ((!vc) && vp))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r11_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vp && vs) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 12. Remove the social premise.

theorem r12_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vs) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r12_conclusion_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vs) && (!((!vu) || (!ve)))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r12_original_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vs) && (!vc)) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r12_probe1_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vs) && ((vu && (!ve)) && ((!vc) && vp))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r12_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vs) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Round 13. Test the goal (u ∧ ¬c) → ¬e.

theorem r13_premises_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    ((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs && vp)))))
      && vs) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r13_conclusion_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vs) && (!((!(vu && (!vc))) || (!ve)))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

theorem r13_original_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vs) && (!vc)) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r13_probe1_witness : ∃ va vx vu ve vf vs vp vc : Bool,
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vs) && ((vu && (!ve)) && ((!vc) && vp))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r13_probe2_excluded (va vx vu ve vf vs vp vc : Bool) :
    (((vu == (va && vx)) && (ve == (!va)) && (vc == (va && (vx && (vf && (vs &&
      vp))))) && vs) && ((vu && vp) && (vf && (vs && (!vc))))) = false := by
  first
  | grind
  | (revert va vx vu ve vf vs vp vc; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vc : Bool,
    (vc) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vu ve vp vc : Bool,
    (((vu && (!ve)) && ((!vc) && vp))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem p2_possible : ∃ vu vf vs vp vc : Bool,
    ((!((vu && vp) && (vf && (vs && (!vc)))))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vu ve vp vc : Bool) :
    (vc && ((vu && (!ve)) && ((!vc) && vp))) = false := by
  first
  | grind
  | (revert vu ve vp vc; decide +kernel)

theorem g_p2_possible : ∃ vu vf vs vp vc : Bool,
    (vc && (!((vu && vp) && (vf && (vs && (!vc)))))) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vu ve vf vs vp vc : Bool,
    ((!((vu && vp) && (vf && (vs && (!vc))))) && ((vu && (!ve)) && ((!vc) && vp))) = true := by
  exact ⟨true, false, false, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vu ve vf vs vp vc : Bool) :
    (vc && (!((vu && vp) && (vf && (vs && (!vc))))) && ((vu && (!ve)) && ((!vc) &&
      vp))) = false := by
  first
  | grind
  | (revert vu ve vf vs vp vc; decide +kernel)

end Philosophy.Tests.Boolean.ParetianLiberal
