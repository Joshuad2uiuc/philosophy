module

import Init

/-!
# Moore · Proof of an external world

Can clearing a prop warning give first warrant?

A display appears to show two correctly placed hands. External props remain logically possible.
Compare ordinary support with support when the presupposition of externality is withdrawn.
Neither test establishes knowledge.

## Boolean variables

* `va` — hands appear at both locations
* `vb` — props possible
* `vc` — credible prop warning received
* `vd` — warning rebutted if present
* `ve` — externality assumed
* `vf` — independent location check passes
* `vg` — ordinary display warrant
* `vh` — display warrant with externality withheld
* `vi` — perception licensed independently of externality
* `vj` — rebuttal independently available without externality

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* display — `a`
* remote — `b`
* warning — `¬c`
* background — `e`
* place — `f`
* policy — `¬i`
* ordinary — `(g ↔ (((a ∧ f) ∧ (e ∨ i)) ∧ ¬b))`
* stripped — `(h ↔ (((a ∧ f) ∧ i) ∧ ¬b))`

Initial goal G — `g`

* P1 (allow) — `((a ∧ b) ∧ ((¬c ∧ f) ∧ (e ∧ (g ∧ ¬h))))`
* P2 (forbid) — `((c ∧ ¬d) ∧ g)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ExternalWorld

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc ve vf vg vh vi : Bool,
    (va && vb && (!vc) && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      (!vb))) && (vh == (((va && vf) && vi) && (!vb)))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc ve vf vg vh vi : Bool,
    ((va && vb && (!vc) && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      (!vb))) && (vh == (((va && vf) && vi) && (!vb)))) && (!vg)) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r0_probe1_excluded (va vb vc ve vf vg vh vi : Bool) :
    ((va && vb && (!vc) && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      (!vb))) && (vh == (((va && vf) && vi) && (!vb)))) && ((va && vb) && (((!vc) &&
      vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc ve vf vg vh vi; decide +kernel)

theorem r0_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && (!vc) && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      (!vb))) && (vh == (((va && vf) && vi) && (!vb)))) && ((vc && (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 1. Set the ordinary premise to (g ↔ (((a ∧ f) ∧ (e ∨ i)) ∧ (¬c ∨ d))).

theorem r1_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && (!vc) && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb)))) = true := by
  exact ⟨true, true, false, false, true, true, true, false, false, by decide⟩

theorem r1_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && (!vc) && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb)))) && (!vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r1_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && (!vc) && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb)))) && ((va && vb) &&
      (((!vc) && vf) && (ve && (vg && (!vh)))))) = true := by
  exact ⟨true, true, false, false, true, true, true, false, false, by decide⟩

theorem r1_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && (!vc) && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb)))) && ((vc && (!vd)) &&
      vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 2. Set the warning premise to c.

theorem r2_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb)))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb)))) && (!vg)) = true := by
  exact ⟨true, true, true, false, true, true, false, false, false, by decide⟩

theorem r2_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb)))) && ((va && vb) &&
      (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r2_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb)))) && ((vc && (!vd)) &&
      vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 3. Set the rebut premise to ¬d.

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && (!vd)) = true := by
  exact ⟨true, true, true, false, true, true, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && (!vd)) && (!vg)) = true := by
  exact ⟨true, true, true, false, true, true, false, false, false, by decide⟩

theorem r3_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && (!vd)) && ((va &&
      vb) && (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r3_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && (!vd)) && ((vc &&
      (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 4. Set the rebut premise to d.

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && (!vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r4_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && ((va && vb)
      && (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r4_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && ((vc &&
      (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 5. Test the goal (g ∧ h).

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && (!(vg &&
      vh))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r5_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && (!vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r5_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && ((va && vb)
      && (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r5_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (!vi) && (vg == (((va && vf) && (ve || vi)) &&
      ((!vc) || vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && ((vc &&
      (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 6. Remove the policy premise.

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && (!(vg && vh))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r6_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && (!vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r6_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && ((va && vb) && (((!vc)
      && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r6_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && (!vb))) && vd) && ((vc && (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 7. Set the stripped premise to (h ↔ (((a ∧ f) ∧ i) ∧ (¬c ∨ d))).

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd) && (!(vg && vh))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r7_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd) && (!vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r7_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd) && ((va && vb) &&
      (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd) && ((vc && (!vd))
      && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 8. Set the policy premise to i.

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) = true := by
  exact ⟨true, true, true, true, true, true, true, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && (!(vg &&
      vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r8_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && (!vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r8_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && ((va &&
      vb) && (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && vf && (vg == (((va && vf) && (ve || vi)) && ((!vc) ||
      vd))) && (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && ((vc &&
      (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 9. Remove the place premise.

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) = true := by
  exact ⟨true, true, true, true, true, false, false, false, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && (!(vg && vh))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, true, by decide⟩

theorem r9_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && (!vg)) = true := by
  exact ⟨true, true, true, true, true, false, false, false, true, by decide⟩

theorem r9_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && ((va && vb) &&
      (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && ((vc && (!vd)) &&
      vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 10. Test the goal (g ↔ h).

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) = true := by
  exact ⟨true, true, true, true, true, false, false, false, true, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && (!(vg == vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r10_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && (!vg)) = true := by
  exact ⟨true, true, true, true, true, false, false, false, true, by decide⟩

theorem r10_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && ((va && vb) &&
      (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi) && ((vc && (!vd)) &&
      vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 11. Set the policy premise to ¬i.

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi)) = true := by
  exact ⟨true, true, true, true, true, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi)) && (!(vg == vh))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r11_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi)) && (!vg)) = true := by
  exact ⟨true, true, true, true, true, false, false, false, false, by decide⟩

theorem r11_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi)) && ((va && vb) &&
      (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && ve && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) &&
      (vh == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi)) && ((vc && (!vd))
      && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 12. Remove the background premise.

theorem r12_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh ==
      (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi)) && (!(vg == vh))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r12_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi)) && (!vg)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, false, by decide⟩

theorem r12_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi)) && ((va && vb) &&
      (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r12_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi)) && ((vc && (!vd)) &&
      vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 13. Set the place premise to ¬f.

theorem r13_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh ==
      (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi) && (!vf)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, false, by decide⟩

theorem r13_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi) && (!vf)) && (!(vg ==
      vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r13_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi) && (!vf)) && (!vg)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, false, by decide⟩

theorem r13_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi) && (!vf)) && ((va &&
      vb) && (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r13_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi) && (!vf)) && ((vc &&
      (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 14. Set the place premise to f.

theorem r14_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh ==
      (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi) && vf) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r14_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi) && vf) && (!(vg ==
      vh))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r14_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi) && vf) && (!vg)) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r14_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi) && vf) && ((va && vb)
      && (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r14_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && (!vi) && vf) && ((vc &&
      (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 15. Set the policy premise to i.

theorem r15_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh ==
      (((va && vf) && vi) && ((!vc) || vd))) && vd && vi && vf) = true := by
  exact ⟨true, true, true, true, false, true, true, true, true, by decide⟩

theorem r15_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi && vf) && (!(vg == vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r15_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi && vf) && (!vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r15_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi && vf) && ((va && vb) &&
      (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r15_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi && vf) && ((vc && (!vd))
      && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 16. Set the background premise to e.

theorem r16_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh ==
      (((va && vf) && vi) && ((!vc) || vd))) && vd && vi && vf && ve) = true := by
  exact ⟨true, true, true, true, true, true, true, true, true, by decide⟩

theorem r16_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi && vf && ve) && (!(vg ==
      vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r16_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi && vf && ve) && (!vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r16_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi && vf && ve) && ((va &&
      vb) && (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r16_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || vd))) && vd && vi && vf && ve) && ((vc &&
      (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 17. Set the stripped premise to (h ↔ (((a ∧ f) ∧ i) ∧ (¬c ∨ (d ∧ j)))).

theorem r17_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh ==
      (((va && vf) && vi) && ((!vc) || (vd && vj)))) && vd && vi && vf && ve) = true := by
  exact ⟨true, true, true, true, true, true, true, false, true, false, by decide⟩

theorem r17_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || (vd && vj)))) && vd && vi && vf && ve) &&
      (!(vg == vh))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, true, false, by decide⟩

theorem r17_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || (vd && vj)))) && vd && vi && vf && ve) &&
      (!vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r17_probe1_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || (vd && vj)))) && vd && vi && vf && ve) &&
      ((va && vb) && (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r17_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || (vd && vj)))) && vd && vi && vf && ve) &&
      ((vc && (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 18. Set the neutral premise to j.

theorem r18_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh ==
      (((va && vf) && vi) && ((!vc) || (vd && vj)))) && vd && vi && vf && ve && vj) = true := by
  exact ⟨true, true, true, true, true, true, true, true, true, true, by decide⟩

theorem r18_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || (vd && vj)))) && vd && vi && vf && ve && vj)
      && (!(vg == vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r18_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || (vd && vj)))) && vd && vi && vf && ve && vj)
      && (!vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r18_probe1_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || (vd && vj)))) && vd && vi && vf && ve && vj)
      && ((va && vb) && (((!vc) && vf) && (ve && (vg && (!vh)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r18_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && vc && (vg == (((va && vf) && (ve || vi)) && ((!vc) || vd))) && (vh
      == (((va && vf) && vi) && ((!vc) || (vd && vj)))) && vd && vi && vf && ve && vj)
      && ((vc && (!vd)) && vg)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vg : Bool,
    (vg) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc ve vf vg vh : Bool,
    (((va && vb) && (((!vc) && vf) && (ve && (vg && (!vh)))))) = true := by
  exact ⟨true, true, false, true, true, true, false, by decide⟩

theorem p2_possible : ∃ vc vd vg : Bool,
    ((!((vc && (!vd)) && vg))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc ve vf vg vh : Bool,
    (vg && ((va && vb) && (((!vc) && vf) && (ve && (vg && (!vh)))))) = true := by
  exact ⟨true, true, false, true, true, true, false, by decide⟩

theorem g_p2_possible : ∃ vc vd vg : Bool,
    (vg && (!((vc && (!vd)) && vg))) = true := by
  exact ⟨false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd ve vf vg vh : Bool,
    ((!((vc && (!vd)) && vg)) && ((va && vb) && (((!vc) && vf) && (ve && (vg &&
      (!vh)))))) = true := by
  exact ⟨true, true, false, false, true, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vd ve vf vg vh : Bool,
    (vg && (!((vc && (!vd)) && vg)) && ((va && vb) && (((!vc) && vf) && (ve && (vg &&
      (!vh)))))) = true := by
  exact ⟨true, true, false, false, true, true, true, false, by decide⟩

end Philosophy.Tests.Boolean.ExternalWorld
