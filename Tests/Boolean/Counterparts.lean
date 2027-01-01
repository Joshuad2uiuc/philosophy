module

import Init

/-!
# Lewis · Counterparts and accidental properties

Can the same counterpart supply both traits?

One target world contains two equally eligible twins L and R. Selection varies with policy. The
test ignores other worlds and nested possibilities.

## Boolean variables

* `va` — L is red
* `vb` — L is tall
* `vc` — R is red
* `vd` — R is tall
* `ve` — L is linked
* `vf` — R is linked

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* red — `((e ∧ a) ∨ (f ∧ c))`
* tall — `((e ∧ b) ∨ (f ∧ d))`
* select — `¬(e ∧ f)`

Initial goal G — `((e ∧ (a ∧ b)) ∨ (f ∧ (c ∧ d)))`

* P1 (allow) — `((e ∧ f) ∧ (((a ∧ ¬b) ∧ (¬c ∧ d)) ∨ ((¬a ∧ b) ∧ (c ∧ ¬d))))`
* P2 (forbid) — `(e ∧ f)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Counterparts

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (!(ve && vf))) = true := by
  exact ⟨true, true, false, false, true, false, by decide⟩

theorem r0_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (!(ve && vf))) &&
      (!((ve && (va && vb)) || (vf && (vc && vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r0_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (!(ve && vf))) &&
      ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) || (((!va) && vb) && (vc &&
      (!vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r0_probe2_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (!(ve && vf))) &&
      (ve && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

-- Round 1. Remove the select premise.

theorem r1_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd))) = true := by
  exact ⟨true, true, false, false, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd))) && (!((ve && (va &&
      vb)) || (vf && (vc && vd))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd))) && ((ve && vf) &&
      (((va && (!vb)) && ((!vc) && vd)) || (((!va) && vb) && (vc && (!vd)))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r1_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd))) && (ve && vf)) = true := by
  exact ⟨true, true, false, false, true, true, by decide⟩

-- Round 2. Set the select premise to (e ∧ f).

theorem r2_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf)) = true := by
  exact ⟨true, true, false, false, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf)) &&
      (!((ve && (va && vb)) || (vf && (vc && vd))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf)) && ((ve
      && vf) && (((va && (!vb)) && ((!vc) && vd)) || (((!va) && vb) && (vc &&
      (!vd)))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r2_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf)) && (ve
      && vf)) = true := by
  exact ⟨true, true, false, false, true, true, by decide⟩

-- Round 3. Set the match premise to (a → c).

theorem r3_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc)) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc)) && (!((ve && (va && vb)) || (vf && (vc && vd))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r3_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc)) && ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) || (((!va) && vb) &&
      (vc && (!vd)))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r3_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc)) && (ve && vf)) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

-- Round 4. Set the match premise to (a ↔ c).

theorem r4_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc)) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc)) && (!((ve && (va && vb)) || (vf && (vc && vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r4_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc)) && ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) || (((!va) && vb) &&
      (vc && (!vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r4_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc)) && (ve && vf)) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

-- Round 5. Test the goal ((a ∧ b) ∧ (c ∧ d)).

theorem r5_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc)) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc)) && (!((va && vb) && (vc && vd)))) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

theorem r5_original_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc)) && (!((ve && (va && vb)) || (vf && (vc && vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r5_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc)) && ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) || (((!va) && vb) &&
      (vc && (!vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r5_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc)) && (ve && vf)) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

-- Round 6. Set the height premise to (b → d).

theorem r6_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc) && ((!vb) || vd)) = true := by
  exact ⟨true, false, true, true, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc) && ((!vb) || vd)) && (!((va && vb) && (vc && vd)))) = true := by
  exact ⟨true, false, true, true, true, true, by decide⟩

theorem r6_original_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc) && ((!vb) || vd)) && (!((ve && (va && vb)) || (vf && (vc && vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r6_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc) && ((!vb) || vd)) && ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) ||
      (((!va) && vb) && (vc && (!vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r6_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && (va ==
      vc) && ((!vb) || vd)) && (ve && vf)) = true := by
  exact ⟨true, false, true, true, true, true, by decide⟩

-- Round 7. Set the match premise to (a → c).

theorem r7_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vb) || vd)) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vb) || vd)) && (!((va && vb) && (vc && vd)))) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r7_original_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vb) || vd)) && (!((ve && (va && vb)) || (vf && (vc && vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r7_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vb) || vd)) && ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) ||
      (((!va) && vb) && (vc && (!vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r7_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vb) || vd)) && (ve && vf)) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

-- Round 8. Test the goal (c ∧ d).

theorem r8_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vb) || vd)) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vb) || vd)) && (!(vc && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r8_original_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vb) || vd)) && (!((ve && (va && vb)) || (vf && (vc && vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r8_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vb) || vd)) && ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) ||
      (((!va) && vb) && (vc && (!vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r8_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vb) || vd)) && (ve && vf)) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

-- Round 9. Set the height premise to (d → b).

theorem r9_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vd) || vb)) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vd) || vb)) && (!(vc && vd))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r9_original_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vd) || vb)) && (!((ve && (va && vb)) || (vf && (vc && vd))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r9_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vd) || vb)) && ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) ||
      (((!va) && vb) && (vc && (!vd)))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r9_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vd) || vb)) && (ve && vf)) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

-- Round 10. Test the goal ((e ∧ (a ∧ b)) ∨ (f ∧ (c ∧ d))).

theorem r10_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vd) || vb)) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vd) || vb)) && (!((ve && (va && vb)) || (vf && (vc && vd))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r10_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vd) || vb)) && ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) ||
      (((!va) && vb) && (vc && (!vd)))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r10_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!va)
      || vc) && ((!vd) || vb)) && (ve && vf)) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

-- Round 11. Set the match premise to (c → a).

theorem r11_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!vc)
      || va) && ((!vd) || vb)) = true := by
  exact ⟨true, true, false, false, true, true, by decide⟩

theorem r11_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!vc)
      || va) && ((!vd) || vb)) && (!((ve && (va && vb)) || (vf && (vc && vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r11_probe1_excluded (va vb vc vd ve vf : Bool) :
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!vc)
      || va) && ((!vd) || vb)) && ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) ||
      (((!va) && vb) && (vc && (!vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r11_probe2_witness : ∃ va vb vc vd ve vf : Bool,
    ((((ve && va) || (vf && vc)) && ((ve && vb) || (vf && vd)) && (ve && vf) && ((!vc)
      || va) && ((!vd) || vb)) && (ve && vf)) = true := by
  exact ⟨true, true, false, false, true, true, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb vc vd ve vf : Bool,
    (((ve && (va && vb)) || (vf && (vc && vd)))) = true := by
  exact ⟨true, true, false, false, true, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd ve vf : Bool,
    (((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) || (((!va) && vb) && (vc &&
      (!vd)))))) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem p2_possible : ∃ ve vf : Bool,
    ((!(ve && vf))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vc vd ve vf : Bool) :
    (((ve && (va && vb)) || (vf && (vc && vd))) && ((ve && vf) && (((va && (!vb)) &&
      ((!vc) && vd)) || (((!va) && vb) && (vc && (!vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem g_p2_possible : ∃ va vb vc vd ve vf : Bool,
    (((ve && (va && vb)) || (vf && (vc && vd))) && (!(ve && vf))) = true := by
  exact ⟨true, true, false, false, true, false, by decide⟩

theorem p1_p2_for_p1_impossible (va vb vc vd ve vf : Bool) :
    ((!(ve && vf)) && ((ve && vf) && (((va && (!vb)) && ((!vc) && vd)) || (((!va) &&
      vb) && (vc && (!vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem g_p1_p2_for_p1_impossible (va vb vc vd ve vf : Bool) :
    (((ve && (va && vb)) || (vf && (vc && vd))) && (!(ve && vf)) && ((ve && vf) &&
      (((va && (!vb)) && ((!vc) && vd)) || (((!va) && vb) && (vc && (!vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

end Philosophy.Tests.Boolean.Counterparts
