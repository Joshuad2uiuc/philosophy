module

import Init

/-!
# Agrippa · The skeptical trilemma

Can a conditional borrowed from pores ground a proof of pores?

E denotes emanations and P denotes pores. The challenged demonstration uses E and a conditional.
P may have separate direct warrant. Test simultaneous equations first, then constrain how credit
can begin.

## Boolean variables

* `va` — E true
* `vb` — conditional from E to P true
* `vc` — P true
* `vd` — independent warrant for E
* `ve` — independent warrant for conditional
* `vf` — conditional may borrow support from P
* `vg` — independent direct warrant for P
* `vh` — conditional credited
* `vi` — P credited

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* truth — `(a ∧ b)`
* inference — `((a ∧ b) → c)`
* observe — `d`
* link — `¬e`
* return — `f`
* direct — `¬g`
* credit — `(h ↔ (e ∨ (f ∧ i)))`
* proof — `(i ↔ (g ∨ (d ∧ h)))`

Initial goal G — `c`

* P1 (allow) — `((a ∧ b) ∧ ((c ∧ d) ∧ (f ∧ (¬e ∧ (¬g ∧ ¬i)))))`
* P2 (forbid) — `(i ∧ (¬e ∧ ¬g))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.SkepticalTrilemma

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r0_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r0_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && ((va && vb) && ((vc && vd) &&
      (vf && ((!ve) && ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r0_probe2_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && (vi && ((!ve) && (!vg)))) = true := by
  exact ⟨true, true, true, true, false, true, false, true, true, by decide⟩

-- Round 1. Test the goal i.

theorem r1_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && (!vi)) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r1_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r1_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && ((va && vb) && ((vc && vd) &&
      (vf && ((!ve) && ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r1_probe2_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && (vi && ((!ve) && (!vg)))) = true := by
  exact ⟨true, true, true, true, false, true, false, true, true, by decide⟩

-- Round 2. Test the goal ¬i.

theorem r2_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && (!(!vi))) = true := by
  exact ⟨true, true, true, true, false, true, false, true, true, by decide⟩

theorem r2_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r2_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && ((va && vb) && ((vc && vd) &&
      (vf && ((!ve) && ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r2_probe2_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) && (vi && ((!ve) && (!vg)))) = true := by
  exact ⟨true, true, true, true, false, true, false, true, true, by decide⟩

-- Round 3. Set the truth premise to a.

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf &&
      vi))) && (vi == (vg || (vd && vh)))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh)))) && (!(!vi))) = true := by
  exact ⟨true, false, false, true, false, true, false, true, true, by decide⟩

theorem r3_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh)))) && (!vc)) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh)))) && ((va && vb) && ((vc && vd) && (vf &&
      ((!ve) && ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r3_probe2_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh)))) && (vi && ((!ve) && (!vg)))) = true := by
  exact ⟨true, false, false, true, false, true, false, true, true, by decide⟩

-- Round 4. Set the factive premise to ((h → b) ∧ (i → c)).

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf &&
      vi))) && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc))) &&
      (!(!vi))) = true := by
  exact ⟨true, true, true, true, false, true, false, true, true, by decide⟩

theorem r4_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc))) &&
      (!vc)) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r4_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc))) &&
      ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r4_probe2_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc))) &&
      (vi && ((!ve) && (!vg)))) = true := by
  exact ⟨true, true, true, true, false, true, false, true, true, by decide⟩

-- Round 5. Set the seed premise to ((h ∨ i) → (e ∨ g)).

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf &&
      vi))) && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) &&
      ((!(vh || vi)) || (ve || vg))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r5_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) &&
      ((!(vh || vi)) || (ve || vg))) && (!(!vi))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r5_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) &&
      ((!(vh || vi)) || (ve || vg))) && (!vc)) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r5_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) &&
      ((!(vh || vi)) || (ve || vg))) && ((va && vb) && ((vc && vd) && (vf && ((!ve) &&
      ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r5_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve || (vf
      && vi))) && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) &&
      ((!(vh || vi)) || (ve || vg))) && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 6. Remove the link premise.

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi))) &&
      (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi))
      || (ve || vg))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg))) && (!(!vi))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, true, by decide⟩

theorem r6_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg))) && (!vc)) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r6_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg))) && ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg) &&
      (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r6_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg))) && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 7. Test the goal i.

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi))) &&
      (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi))
      || (ve || vg))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg))) && (!vi)) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r7_original_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg))) && (!vc)) = true := by
  exact ⟨true, false, false, true, false, true, false, false, false, by decide⟩

theorem r7_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg))) && ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg) &&
      (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem r7_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg))) && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 8. Set the link premise to e.

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi))) &&
      (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi))
      || (ve || vg)) && ve) = true := by
  exact ⟨true, true, true, true, true, true, false, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg)) && ve) && (!vi)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r8_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg)) && ve) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r8_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg)) && ve) && ((va && vb) && ((vc && vd) && (vf && ((!ve) &&
      ((!vg) && (!vi))))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vd && vf && (!vg) && (vh == (ve || (vf && vi)))
      && (vi == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh ||
      vi)) || (ve || vg)) && ve) && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 9. Remove the observe premise.

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vf && (!vg) && (vh == (ve || (vf && vi))) && (vi
      == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) ||
      (ve || vg)) && ve) = true := by
  exact ⟨true, true, true, false, true, true, false, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vf && (!vg) && (vh == (ve || (vf && vi))) && (vi
      == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) ||
      (ve || vg)) && ve) && (!vi)) = true := by
  exact ⟨true, true, true, false, true, true, false, true, false, by decide⟩

theorem r9_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && (!vg) && (vh == (ve || (vf && vi))) && (vi
      == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) ||
      (ve || vg)) && ve) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r9_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && (!vg) && (vh == (ve || (vf && vi))) && (vi
      == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) ||
      (ve || vg)) && ve) && ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg) &&
      (!vi))))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && (!vg) && (vh == (ve || (vf && vi))) && (vi
      == (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) ||
      (ve || vg)) && ve) && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 10. Set the direct premise to g.

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve) = true := by
  exact ⟨true, true, true, false, true, true, true, true, true, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve) && (!vi)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r10_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r10_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve) && ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg) &&
      (!vi))))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve) && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 11. Test the goal (d ∧ h).

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve) = true := by
  exact ⟨true, true, true, false, true, true, true, true, true, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve) && (!(vd && vh))) = true := by
  exact ⟨true, true, true, false, true, true, true, true, true, by decide⟩

theorem r11_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r11_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve) && ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg) &&
      (!vi))))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve) && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 12. Set the observe premise to d.

theorem r12_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve && vd) = true := by
  exact ⟨true, true, true, true, true, true, true, true, true, by decide⟩

theorem r12_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve && vd) && (!(vd && vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r12_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve && vd) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r12_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve && vd) && ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg) &&
      (!vi))))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r12_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && ve && vd) && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 13. Set the link premise to ¬e.

theorem r13_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && (!ve) && vd) = true := by
  exact ⟨true, true, true, true, false, true, true, true, true, by decide⟩

theorem r13_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && (!ve) && vd) && (!(vd && vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r13_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && (!ve) && vd) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r13_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && (!ve) && vd) && ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg)
      && (!vi))))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r13_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && (!ve) && vd) && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 14. Test the goal (d ∧ e).

theorem r14_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && (!ve) && vd) = true := by
  exact ⟨true, true, true, true, false, true, true, true, true, by decide⟩

theorem r14_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && (!ve) && vd) && (!(vd && ve))) = true := by
  exact ⟨true, true, true, true, false, true, true, true, true, by decide⟩

theorem r14_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && (!ve) && vd) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r14_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && (!ve) && vd) && ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg)
      && (!vi))))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r14_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && ((!(va && vb)) || vc) && vf && vg && (vh == (ve || (vf && vi))) && (vi ==
      (vg || (vd && vh))) && (((!vh) || vb) && ((!vi) || vc)) && ((!(vh || vi)) || (ve
      || vg)) && (!ve) && vd) && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vc : Bool,
    (vc) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd ve vf vg vi : Bool,
    (((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, by decide⟩

theorem p2_possible : ∃ ve vg vi : Bool,
    ((!(vi && ((!ve) && (!vg))))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vd ve vf vg vi : Bool,
    (vc && ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, by decide⟩

theorem g_p2_possible : ∃ vc ve vg vi : Bool,
    (vc && (!(vi && ((!ve) && (!vg))))) = true := by
  exact ⟨true, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd ve vf vg vi : Bool,
    ((!(vi && ((!ve) && (!vg)))) && ((va && vb) && ((vc && vd) && (vf && ((!ve) &&
      ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vd ve vf vg vi : Bool,
    (vc && (!(vi && ((!ve) && (!vg)))) && ((va && vb) && ((vc && vd) && (vf && ((!ve)
      && ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, by decide⟩

-- Combined premises using round 0 as the reference. Test G and the raw probe patterns.
-- truth — (a ∧ b)
-- inference — ((a ∧ b) → c)
-- observe — d
-- link — ¬e
-- return — f
-- direct — ¬g
-- credit — (h ↔ (e ∨ (f ∧ i)))
-- proof — (i ↔ (g ∨ (d ∧ h)))
-- seed — ((h ∨ i) → (e ∨ g))

theorem combined_possible : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh))) && ((!(vh || vi)) || (ve || vg))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem combined_failure_impossible (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh))) && ((!(vh || vi)) || (ve || vg))
      && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem combined_p1_possible : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh))) && ((!(vh || vi)) || (ve || vg))
      && ((va && vb) && ((vc && vd) && (vf && ((!ve) && ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem combined_p2_impossible (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh))) && ((!(vh || vi)) || (ve || vg))
      && (vi && ((!ve) && (!vg)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Reversion 1. Remove seed. Keep the other combined premises.

theorem revert1_possible : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh)))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem revert1_failure_impossible (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh))) && (!vc)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem revert1_p1_possible : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh))) && ((va && vb) && ((vc && vd) &&
      (vf && ((!ve) && ((!vg) && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, false, by decide⟩

theorem revert1_p2_possible : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && ((!(va && vb)) || vc) && vd && (!ve) && vf && (!vg) && (vh == (ve
      || (vf && vi))) && (vi == (vg || (vd && vh))) && (vi && ((!ve) && (!vg)))) = true := by
  exact ⟨true, true, true, true, false, true, false, true, true, by decide⟩

end Philosophy.Tests.Boolean.SkepticalTrilemma
