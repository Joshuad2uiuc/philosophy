module

import Init

/-!
# Russell · Self-membership

How long must an escaped separator stay out of circulation?

A, B and C have designated diagonal subsets R, S and T. We track just the self-test at T, old
membership and equality with earlier candidates. These Boolean constraints are necessary tests,
without a universe of all subsets.

## Boolean variables

* `va` — R belongs to B
* `vb` — S belongs to C
* `vc` — R belongs to C
* `vd` — T belongs to C
* `ve` — T belongs to itself
* `vf` — T equals R
* `vg` — T equals S
* `vh` — an old member X of B remains in C
* `vi` — X is a subset of B
* `vj` — R is a subset of B

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* first — `a`
* second — `b`
* diagonal — `e ↔ (d ∧ ¬e)`
* identity — `(f → (c ↔ d)) ∧ (g → (b ↔ d))`

Initial goal G — `¬g`

* P1 (allow) — `(a ∧ (b ∧ c)) ∧ (¬h ∧ ¬i)`
* P2 (forbid) — `(c ∧ f) ∨ (b ∧ g)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.SelfMembership

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd)))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem r0_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd)))) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r0_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd)))) && ((va && (vb && vc)) && ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, by decide⟩

theorem r0_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd)))) && ((vc && vf) || (vb && vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 1. Test the goal ¬g ∧ ¬f.

theorem r1_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd)))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd)))) && (!((!vg) && (!vf)))) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r1_original_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd)))) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r1_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd)))) && ((va && (vb && vc)) && ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, by decide⟩

theorem r1_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd)))) && ((vc && vf) || (vb && vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 2. Set the retainx premise to h.

theorem r2_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && vh) = true := by
  exact ⟨true, true, false, false, false, false, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && vh) && (!((!vg) && (!vf)))) = true := by
  exact ⟨true, true, false, false, false, true, false, true, by decide⟩

theorem r2_original_excluded (va vb vc vd ve vf vg vh : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && vh) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r2_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && vh) && ((va && (vb && vc)) && ((!vh) && (!vi)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r2_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && vh) && ((vc && vf) || (vb && vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 3. Set the extension premise to a → c.

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && vh && ((!va) || vc)) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && vh && ((!va) || vc)) && (!((!vg) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r3_original_excluded (va vb vc vd ve vf vg vh : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && vh && ((!va) || vc)) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r3_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && vh && ((!va) || vc)) && ((va && (vb && vc)) && ((!vh) && (!vi)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r3_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && vh && ((!va) || vc)) && ((vc && vf) || (vb && vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 4. Set the retainx premise to h ↔ i.

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && ((!va) || vc)) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && ((!va) || vc)) && (!((!vg) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r4_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && ((!va) || vc)) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r4_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && ((!va) || vc)) && ((va && (vb && vc)) && ((!vh) &&
      (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, by decide⟩

theorem r4_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && ((!va) || vc)) && ((vc && vf) || (vb && vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 5. Set the extension premise to c ↔ j.

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj)) = true := by
  exact ⟨true, true, false, false, false, false, false, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj)) && (!((!vg) && (!vf)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, false, false, by decide⟩

theorem r5_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj)) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r5_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj)) && ((va && (vb && vc)) && ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r5_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj)) && ((vc && vf) || (vb && vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 6. Test the goal ¬f ∧ h.

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj)) = true := by
  exact ⟨true, true, false, false, false, false, false, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj)) && (!((!vf) && vh))) = true := by
  exact ⟨true, true, false, false, false, false, false, false, false, false, by decide⟩

theorem r6_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj)) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r6_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj)) && ((va && (vb && vc)) && ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r6_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj)) && ((vc && vf) || (vb && vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 7. Set the transitivity premise to a → j.

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && (!((!vf) && vh))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r7_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r7_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && ((va && (vb && vc)) &&
      ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r7_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && ((vc && vf) || (vb &&
      vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 8. Set the lost premise to ¬i.

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && (!vi)) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && (!vi)) && (!((!vf) &&
      vh))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r8_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && (!vi)) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r8_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && (!vi)) && ((va && (vb &&
      vc)) && ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r8_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && (!vi)) && ((vc && vf) ||
      (vb && vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 9. Test the goal (¬f ∧ ¬g) ∧ ¬h.

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && (!vi)) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r9_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && (!vi)) && (!(((!vf) &&
      (!vg)) && (!vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r9_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && (!vi)) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r9_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && (!vi)) && ((va && (vb &&
      vc)) && ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r9_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && (!vi)) && ((vc && vf) ||
      (vb && vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 10. Remove the lost premise.

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && (!(((!vf) && (!vg)) &&
      (!vh)))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, true, true, by decide⟩

theorem r10_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r10_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && ((va && (vb && vc)) &&
      ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r10_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && ((vc && vf) || (vb &&
      vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 11. Test the goal (¬f ∧ ¬g) ∧ h.

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && (!(((!vf) && (!vg)) &&
      vh))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r11_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r11_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && ((va && (vb && vc)) &&
      ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, false, false, true, by decide⟩

theorem r11_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj)) && ((vc && vf) || (vb &&
      vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 12. Set the transfer premise to j → i.

theorem r12_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && ((!vj) || vi)) = true := by
  exact ⟨true, true, true, false, false, false, false, true, true, true, by decide⟩

theorem r12_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && ((!vj) || vi)) &&
      (!(((!vf) && (!vg)) && vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r12_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && ((!vj) || vi)) &&
      (!(!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r12_probe1_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && ((!vj) || vi)) && ((va &&
      (vb && vc)) && ((!vh) && (!vi)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r12_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    ((va && vb && (ve == (vd && (!ve))) && (((!vf) || (vc == vd)) && ((!vg) || (vb ==
      vd))) && (vh == vi) && (vc == vj) && ((!va) || vj) && ((!vj) || vi)) && ((vc &&
      vf) || (vb && vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vg : Bool,
    ((!vg)) = true := by
  exact ⟨false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vh vi : Bool,
    (((va && (vb && vc)) && ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem p2_possible : ∃ vb vc vf vg : Bool,
    ((!((vc && vf) || (vb && vg)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vg vh vi : Bool,
    ((!vg) && ((va && (vb && vc)) && ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, by decide⟩

theorem g_p2_possible : ∃ vb vc vf vg : Bool,
    ((!vg) && (!((vc && vf) || (vb && vg)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vf vg vh vi : Bool,
    ((!((vc && vf) || (vb && vg))) && ((va && (vb && vc)) && ((!vh) && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vf vg vh vi : Bool,
    ((!vg) && (!((vc && vf) || (vb && vg))) && ((va && (vb && vc)) && ((!vh) &&
      (!vi)))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

end Philosophy.Tests.Boolean.SelfMembership
