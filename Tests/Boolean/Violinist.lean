module

import Init

/-!
# Thomson · The violinist

Does an exhausted host owe the last hour?

Two hosts have endured the same forced connection. One hour suffices to complete rescue. Compare
recovered and exhausted variants. Only continued use is assessed, leaving other ways to harm or
help aside.

## Boolean variables

* `ve` — host is exhausted
* `vm` — remaining burden counts as modest
* `vd` — host must give the hour
* `vc` — violinist has a directed claim to this hour
* `vp` — host has made a binding undertaking for this hour
* `vb` — equally effective immediate backup is available
* `vh` — exhaustion makes continued use seriously costly

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* cost — `m`
* duty — `(d ↔ (m ∨ c))`
* right — `(c ↔ p)`
* promise — `¬p`
* access — `¬b`

Initial goal G — `(d ∧ ¬c)`

* P1 (allow) — `¬e ∧ m ∧ ¬b ∧ ¬p ∧ d ∧ ¬c`
* P2 (forbid) — `e ∧ h ∧ ¬p ∧ ¬b ∧ c`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Violinist

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vm vd vc vp vb : Bool,
    (vm && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) = true := by
  exact ⟨true, true, false, false, false, by decide⟩

theorem r0_conclusion_excluded (vm vd vc vp vb : Bool) :
    ((vm && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && (!(vd && (!vc)))) = false := by
  first
  | grind
  | (revert vm vd vc vp vb; decide +kernel)

theorem r0_probe1_witness : ∃ ve vm vd vc vp vb : Bool,
    ((vm && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && ((((((!ve) && vm)
      && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, by decide⟩

theorem r0_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    ((vm && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && ((((ve && vh) &&
      (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 1. Set the cost premise to ¬m.

theorem r1_premises_witness : ∃ vm vd vc vp vb : Bool,
    ((!vm) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vm vd vc vp vb : Bool,
    (((!vm) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && (!(vd &&
      (!vc)))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem r1_probe1_excluded (ve vm vd vc vp vb : Bool) :
    (((!vm) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && ((((((!ve) &&
      vm) && (!vb)) && (!vp)) && vd) && (!vc))) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb; decide +kernel)

theorem r1_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((!vm) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && ((((ve && vh) &&
      (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 2. Set the cost premise to (m ↔ ¬e).

theorem r2_premises_witness : ∃ ve vm vd vc vp vb : Bool,
    ((vm == (!ve)) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ ve vm vd vc vp vb : Bool,
    (((vm == (!ve)) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && (!(vd &&
      (!vc)))) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ ve vm vd vc vp vb : Bool,
    (((vm == (!ve)) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) &&
      ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, by decide⟩

theorem r2_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!ve)) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && ((((ve
      && vh) && (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 3. Test the goal ((d ↔ ¬e) ∧ ¬c).

theorem r3_premises_witness : ∃ ve vm vd vc vp vb : Bool,
    ((vm == (!ve)) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r3_conclusion_excluded (ve vm vd vc vp vb : Bool) :
    (((vm == (!ve)) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && (!((vd
      == (!ve)) && (!vc)))) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb; decide +kernel)

theorem r3_original_witness : ∃ ve vm vd vc vp vb : Bool,
    (((vm == (!ve)) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && (!(vd &&
      (!vc)))) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ ve vm vd vc vp vb : Bool,
    (((vm == (!ve)) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) &&
      ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, by decide⟩

theorem r3_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!ve)) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) && ((((ve
      && vh) && (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 4. Set the cost premise to (m ↔ ¬(e ∧ h)).

theorem r4_premises_witness : ∃ ve vm vd vc vp vb vh : Bool,
    ((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) &&
      (!((vd == (!ve)) && (!vc)))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r4_original_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) &&
      (!(vd && (!vc)))) = true := by
  exact ⟨true, false, false, false, false, false, true, by decide⟩

theorem r4_probe1_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) &&
      ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r4_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb)) &&
      ((((ve && vh) && (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 5. Set the severity premise to (h → e).

theorem r5_premises_witness : ∃ ve vm vd vc vp vb vh : Bool,
    ((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb) &&
      ((!vh) || ve)) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb) &&
      ((!vh) || ve)) && (!((vd == (!ve)) && (!vc)))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r5_original_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb) &&
      ((!vh) || ve)) && (!(vd && (!vc)))) = true := by
  exact ⟨true, false, false, false, false, false, true, by decide⟩

theorem r5_probe1_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb) &&
      ((!vh) || ve)) && ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r5_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb) &&
      ((!vh) || ve)) && ((((ve && vh) && (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 6. Test the goal ((d ↔ ¬h) ∧ ¬c).

theorem r6_premises_witness : ∃ ve vm vd vc vp vb vh : Bool,
    ((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb) &&
      ((!vh) || ve)) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r6_conclusion_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb) &&
      ((!vh) || ve)) && (!((vd == (!vh)) && (!vc)))) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

theorem r6_original_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb) &&
      ((!vh) || ve)) && (!(vd && (!vc)))) = true := by
  exact ⟨true, false, false, false, false, false, true, by decide⟩

theorem r6_probe1_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb) &&
      ((!vh) || ve)) && ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r6_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && (!vb) &&
      ((!vh) || ve)) && ((((ve && vh) && (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 7. Remove the access premise.

theorem r7_premises_witness : ∃ ve vm vd vc vp vh : Bool,
    ((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && ((!vh) ||
      ve)) = true := by
  exact ⟨false, true, true, false, false, false, by decide⟩

theorem r7_conclusion_excluded (ve vm vd vc vp vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && ((!vh) ||
      ve)) && (!((vd == (!vh)) && (!vc)))) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vh; decide +kernel)

theorem r7_original_witness : ∃ ve vm vd vc vp vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && ((!vh) ||
      ve)) && (!(vd && (!vc)))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r7_probe1_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && ((!vh) ||
      ve)) && ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r7_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && ((!vh) ||
      ve)) && ((((ve && vh) && (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 8. Test the goal ((d ↔ (¬h ∧ ¬b)) ∧ ¬c).

theorem r8_premises_witness : ∃ ve vm vd vc vp vh : Bool,
    ((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && ((!vh) ||
      ve)) = true := by
  exact ⟨false, true, true, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && ((!vh) ||
      ve)) && (!((vd == ((!vh) && (!vb))) && (!vc)))) = true := by
  exact ⟨false, true, true, false, false, true, false, by decide⟩

theorem r8_original_witness : ∃ ve vm vd vc vp vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && ((!vh) ||
      ve)) && (!(vd && (!vc)))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r8_probe1_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && ((!vh) ||
      ve)) && ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r8_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == (vm || vc)) && (vc == vp) && (!vp) && ((!vh) ||
      ve)) && ((((ve && vh) && (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 9. Set the duty premise to (d ↔ ((m ∧ ¬b) ∨ c)).

theorem r9_premises_witness : ∃ ve vm vd vc vp vb vh : Bool,
    ((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && (!vp) &&
      ((!vh) || ve)) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r9_conclusion_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && (!vp) &&
      ((!vh) || ve)) && (!((vd == ((!vh) && (!vb))) && (!vc)))) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

theorem r9_original_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && (!vp) &&
      ((!vh) || ve)) && (!(vd && (!vc)))) = true := by
  exact ⟨false, true, false, false, false, true, false, by decide⟩

theorem r9_probe1_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && (!vp) &&
      ((!vh) || ve)) && ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r9_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && (!vp) &&
      ((!vh) || ve)) && ((((ve && vh) && (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 10. Remove the promise premise.

theorem r10_premises_witness : ∃ ve vm vd vc vp vb vh : Bool,
    ((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && ((!vh) ||
      ve)) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && ((!vh)
      || ve)) && (!((vd == ((!vh) && (!vb))) && (!vc)))) = true := by
  exact ⟨false, true, true, true, true, false, false, by decide⟩

theorem r10_original_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && ((!vh)
      || ve)) && (!(vd && (!vc)))) = true := by
  exact ⟨false, true, true, true, true, false, false, by decide⟩

theorem r10_probe1_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && ((!vh)
      || ve)) && ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r10_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && ((!vh)
      || ve)) && ((((ve && vh) && (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Round 11. Test the goal (d ↔ (p ∨ (¬h ∧ ¬b))).

theorem r11_premises_witness : ∃ ve vm vd vc vp vb vh : Bool,
    ((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && ((!vh) ||
      ve)) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r11_conclusion_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && ((!vh)
      || ve)) && (!(vd == (vp || ((!vh) && (!vb)))))) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

theorem r11_original_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && ((!vh)
      || ve)) && (!(vd && (!vc)))) = true := by
  exact ⟨false, true, true, true, true, false, false, by decide⟩

theorem r11_probe1_witness : ∃ ve vm vd vc vp vb vh : Bool,
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && ((!vh)
      || ve)) && ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r11_probe2_excluded (ve vm vd vc vp vb vh : Bool) :
    (((vm == (!(ve && vh))) && (vd == ((vm && (!vb)) || vc)) && (vc == vp) && ((!vh)
      || ve)) && ((((ve && vh) && (!vp)) && (!vb)) && vc)) = false := by
  first
  | grind
  | (revert ve vm vd vc vp vb vh; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vd vc : Bool,
    ((vd && (!vc))) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_for_p1_possible : ∃ ve vm vd vc vp vb : Bool,
    (((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, by decide⟩

theorem p2_possible : ∃ ve vc vp vb vh : Bool,
    ((!((((ve && vh) && (!vp)) && (!vb)) && vc))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ ve vm vd vc vp vb : Bool,
    ((vd && (!vc)) && ((((((!ve) && vm) && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, by decide⟩

theorem g_p2_possible : ∃ ve vd vc vp vb vh : Bool,
    ((vd && (!vc)) && (!((((ve && vh) && (!vp)) && (!vb)) && vc))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ ve vm vd vc vp vb vh : Bool,
    ((!((((ve && vh) && (!vp)) && (!vb)) && vc)) && ((((((!ve) && vm) && (!vb)) &&
      (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ ve vm vd vc vp vb vh : Bool,
    ((vd && (!vc)) && (!((((ve && vh) && (!vp)) && (!vb)) && vc)) && ((((((!ve) && vm)
      && (!vb)) && (!vp)) && vd) && (!vc))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

end Philosophy.Tests.Boolean.Violinist
