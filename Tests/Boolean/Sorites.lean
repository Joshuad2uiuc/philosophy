module

import Init

/-!
# The sorites · Where does the heap end?

Does a usage cue protect the ten-grain judgment?

Ten counts as a heap at home, where the judge says yes. A comparison practice may move its first
heap to eleven. Only the comparison answer varies.

## Boolean variables

* `va` — threshold moves to eleven
* `vb` — practice is nearby
* `vc` — cue signals a move
* `vd` — judge attends to cue
* `ve` — judge answers
* `vf` — judge would select yes if answering

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* shift — `a`
* range — `b`
* speak — `e`
* habit — `f`

Initial goal G — `(b ∧ (e ∧ (f ↔ a)))`

* P1 (allow) — `((a ∧ b) ∧ ((c ∧ d) ∧ (e ∧ ¬f)))`
* P2 (forbid) — `((a ∧ b) ∧ (e ∧ f))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Sorites

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb ve vf : Bool,
    (va && vb && ve && vf) = true := by
  exact ⟨true, true, true, true, by decide⟩

theorem r0_conclusion_excluded (va vb ve vf : Bool) :
    ((va && vb && ve && vf) && (!(vb && (ve && (vf == va))))) = false := by
  first
  | grind
  | (revert va vb ve vf; decide +kernel)

theorem r0_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((va && vb && ve && vf) && ((va && vb) && ((vc && vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r0_probe2_witness : ∃ va vb ve vf : Bool,
    ((va && vb && ve && vf) && ((va && vb) && (ve && vf))) = true := by
  exact ⟨true, true, true, true, by decide⟩

-- Round 1. Set the habit premise to (f ↔ ¬(c ∧ d)).

theorem r1_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (va && vb && ve && (vf == (!(vc && vd)))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb && ve && (vf == (!(vc && vd)))) && (!(vb && (ve && (vf == va))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb && ve && (vf == (!(vc && vd)))) && ((va && vb) && ((vc && vd) && (ve &&
      (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r1_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb && ve && (vf == (!(vc && vd)))) && ((va && vb) && (ve && vf))) = true := by
  exact ⟨true, true, false, false, true, true, by decide⟩

-- Round 2. Set the signal premise to (a → c).

theorem r2_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc)) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc)) && (!(vb && (ve && (vf
      == va))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc)) && ((va && vb) && ((vc
      && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r2_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc)) && ((va && vb) && (ve
      && vf))) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

-- Round 3. Set the uptake premise to d.

theorem r3_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && (!(vb && (ve
      && (vf == va))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r3_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && ((va && vb)
      && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r3_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && ((va && vb)
      && (ve && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 4. Test the goal (b → (e → (f ↔ ¬a))).

theorem r4_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && (!((!vb) ||
      ((!ve) || (vf == (!va)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r4_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && (!(vb && (ve
      && (vf == va))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r4_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && ((va && vb)
      && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r4_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((va && vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && ((va && vb)
      && (ve && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 5. Remove the shift premise.

theorem r5_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) = true := by
  exact ⟨false, true, true, true, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && (!((!vb) || ((!ve)
      || (vf == (!va)))))) = true := by
  exact ⟨false, true, true, true, true, false, by decide⟩

theorem r5_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && (!(vb && (ve && (vf
      == va))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r5_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && ((va && vb) && ((vc
      && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r5_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((vb && ve && (vf == (!(vc && vd))) && ((!va) || vc) && vd) && ((va && vb) && (ve
      && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 6. Set the signal premise to (a ↔ c).

theorem r6_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (vb && ve && (vf == (!(vc && vd))) && (va == vc) && vd) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r6_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((vb && ve && (vf == (!(vc && vd))) && (va == vc) && vd) && (!((!vb) || ((!ve) ||
      (vf == (!va)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r6_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ve && (vf == (!(vc && vd))) && (va == vc) && vd) && (!(vb && (ve && (vf ==
      va))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r6_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ve && (vf == (!(vc && vd))) && (va == vc) && vd) && ((va && vb) && ((vc &&
      vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r6_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((vb && ve && (vf == (!(vc && vd))) && (va == vc) && vd) && ((va && vb) && (ve &&
      vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 7. Remove the uptake premise.

theorem r7_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (vb && ve && (vf == (!(vc && vd))) && (va == vc)) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ve && (vf == (!(vc && vd))) && (va == vc)) && (!((!vb) || ((!ve) || (vf ==
      (!va)))))) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

theorem r7_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ve && (vf == (!(vc && vd))) && (va == vc)) && (!(vb && (ve && (vf ==
      va))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r7_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ve && (vf == (!(vc && vd))) && (va == vc)) && ((va && vb) && ((vc && vd)
      && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r7_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ve && (vf == (!(vc && vd))) && (va == vc)) && ((va && vb) && (ve && vf))) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

-- Round 8. Set the speak premise to (¬d → ¬e).

theorem r8_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (vb && ((!(!vd)) || (!ve)) && (vf == (!(vc && vd))) && (va == vc)) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((vb && ((!(!vd)) || (!ve)) && (vf == (!(vc && vd))) && (va == vc)) && (!((!vb) ||
      ((!ve) || (vf == (!va)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r8_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ((!(!vd)) || (!ve)) && (vf == (!(vc && vd))) && (va == vc)) && (!(vb &&
      (ve && (vf == va))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r8_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ((!(!vd)) || (!ve)) && (vf == (!(vc && vd))) && (va == vc)) && ((va && vb)
      && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r8_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((vb && ((!(!vd)) || (!ve)) && (vf == (!(vc && vd))) && (va == vc)) && ((va && vb)
      && (ve && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 9. Test the goal (b → (e ∧ (f ↔ ¬a))).

theorem r9_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (vb && ((!(!vd)) || (!ve)) && (vf == (!(vc && vd))) && (va == vc)) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ((!(!vd)) || (!ve)) && (vf == (!(vc && vd))) && (va == vc)) && (!((!vb) ||
      (ve && (vf == (!va)))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r9_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ((!(!vd)) || (!ve)) && (vf == (!(vc && vd))) && (va == vc)) && (!(vb &&
      (ve && (vf == va))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r9_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && ((!(!vd)) || (!ve)) && (vf == (!(vc && vd))) && (va == vc)) && ((va && vb)
      && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r9_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((vb && ((!(!vd)) || (!ve)) && (vf == (!(vc && vd))) && (va == vc)) && ((va && vb)
      && (ve && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 10. Set the speak premise to (e ↔ d).

theorem r10_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (vb && (ve == vd) && (vf == (!(vc && vd))) && (va == vc)) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && (ve == vd) && (vf == (!(vc && vd))) && (va == vc)) && (!((!vb) || (ve &&
      (vf == (!va)))))) = true := by
  exact ⟨false, true, false, false, false, true, by decide⟩

theorem r10_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && (ve == vd) && (vf == (!(vc && vd))) && (va == vc)) && (!(vb && (ve && (vf
      == va))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r10_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((vb && (ve == vd) && (vf == (!(vc && vd))) && (va == vc)) && ((va && vb) && ((vc
      && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r10_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((vb && (ve == vd) && (vf == (!(vc && vd))) && (va == vc)) && ((va && vb) && (ve
      && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 11. Remove the range premise.

theorem r11_premises_witness : ∃ va vc vd ve vf : Bool,
    ((ve == vd) && (vf == (!(vc && vd))) && (va == vc)) = true := by
  exact ⟨true, true, true, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve == vd) && (vf == (!(vc && vd))) && (va == vc)) && (!((!vb) || (ve && (vf ==
      (!va)))))) = true := by
  exact ⟨false, true, false, false, false, true, by decide⟩

theorem r11_original_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve == vd) && (vf == (!(vc && vd))) && (va == vc)) && (!(vb && (ve && (vf ==
      va))))) = true := by
  exact ⟨true, false, true, true, true, false, by decide⟩

theorem r11_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve == vd) && (vf == (!(vc && vd))) && (va == vc)) && ((va && vb) && ((vc && vd)
      && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r11_probe2_excluded (va vb vc vd ve vf : Bool) :
    (((ve == vd) && (vf == (!(vc && vd))) && (va == vc)) && ((va && vb) && (ve &&
      vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 12. Set the uptake premise to (b → d).

theorem r12_premises_witness : ∃ va vb vc vd ve vf : Bool,
    ((ve == vd) && (vf == (!(vc && vd))) && (va == vc) && ((!vb) || vd)) = true := by
  exact ⟨true, false, true, true, true, false, by decide⟩

theorem r12_conclusion_excluded (va vb vc vd ve vf : Bool) :
    (((ve == vd) && (vf == (!(vc && vd))) && (va == vc) && ((!vb) || vd)) && (!((!vb)
      || (ve && (vf == (!va)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r12_original_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve == vd) && (vf == (!(vc && vd))) && (va == vc) && ((!vb) || vd)) && (!(vb &&
      (ve && (vf == va))))) = true := by
  exact ⟨true, false, true, true, true, false, by decide⟩

theorem r12_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve == vd) && (vf == (!(vc && vd))) && (va == vc) && ((!vb) || vd)) && ((va &&
      vb) && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r12_probe2_excluded (va vb vc vd ve vf : Bool) :
    (((ve == vd) && (vf == (!(vc && vd))) && (va == vc) && ((!vb) || vd)) && ((va &&
      vb) && (ve && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb ve vf : Bool,
    ((vb && (ve && (vf == va)))) = true := by
  exact ⟨false, true, true, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd ve vf : Bool,
    (((va && vb) && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem p2_possible : ∃ va vb ve vf : Bool,
    ((!((va && vb) && (ve && vf)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vc vd ve vf : Bool) :
    ((vb && (ve && (vf == va))) && ((va && vb) && ((vc && vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem g_p2_possible : ∃ va vb ve vf : Bool,
    ((vb && (ve && (vf == va))) && (!((va && vb) && (ve && vf)))) = true := by
  exact ⟨false, true, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd ve vf : Bool,
    ((!((va && vb) && (ve && vf))) && ((va && vb) && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vc vd ve vf : Bool) :
    ((vb && (ve && (vf == va))) && (!((va && vb) && (ve && vf))) && ((va && vb) &&
      ((vc && vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

end Philosophy.Tests.Boolean.Sorites
