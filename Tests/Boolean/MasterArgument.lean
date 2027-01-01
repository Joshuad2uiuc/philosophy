module

import Init

/-!
# Berkeley · The Master Argument

Does a print-free park require an observer?

The same tree occurs in two represented scenes A and B. All visible details except a print
match. The actual act of imagining A is external to both scenes. A positive match allows extra
details.

## Boolean variables

* `va` — I imagine A
* `vb` — A has an observer
* `vc` — B has an observer
* `vd` — A has a print
* `ve` — B has a print
* `vf` — all actual viewing in B uses the walkway
* `vg` — my viewpoint is represented in A

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* act — `a`
* empty — `¬b`
* second — `c`
* path — `¬d`
* trace — `(c → e)`

Initial goal G — `(c ∧ (d → e))`

* P1 (allow) — `((a ∧ ¬b) ∧ (c ∧ (¬d ∧ ¬e)))`
* P2 (forbid) — `(g ∧ ¬b)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.MasterArgument

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve : Bool,
    (va && (!vb) && vc && (!vd) && ((!vc) || ve)) = true := by
  exact ⟨true, false, true, false, true, by decide⟩

theorem r0_conclusion_excluded (va vb vc vd ve : Bool) :
    ((va && (!vb) && vc && (!vd) && ((!vc) || ve)) && (!(vc && ((!vd) || ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve; decide +kernel)

theorem r0_probe1_excluded (va vb vc vd ve : Bool) :
    ((va && (!vb) && vc && (!vd) && ((!vc) || ve)) && ((va && (!vb)) && (vc && ((!vd)
      && (!ve))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve; decide +kernel)

theorem r0_probe2_witness : ∃ va vb vc vd ve vg : Bool,
    ((va && (!vb) && vc && (!vd) && ((!vc) || ve)) && (vg && (!vb))) = true := by
  exact ⟨true, false, true, false, true, true, by decide⟩

-- Round 1. Test the goal (c ∧ (d ↔ e)).

theorem r1_premises_witness : ∃ va vb vc vd ve : Bool,
    (va && (!vb) && vc && (!vd) && ((!vc) || ve)) = true := by
  exact ⟨true, false, true, false, true, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve : Bool,
    ((va && (!vb) && vc && (!vd) && ((!vc) || ve)) && (!(vc && (vd == ve)))) = true := by
  exact ⟨true, false, true, false, true, by decide⟩

theorem r1_original_excluded (va vb vc vd ve : Bool) :
    ((va && (!vb) && vc && (!vd) && ((!vc) || ve)) && (!(vc && ((!vd) || ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve; decide +kernel)

theorem r1_probe1_excluded (va vb vc vd ve : Bool) :
    ((va && (!vb) && vc && (!vd) && ((!vc) || ve)) && ((va && (!vb)) && (vc && ((!vd)
      && (!ve))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve; decide +kernel)

theorem r1_probe2_witness : ∃ va vb vc vd ve vg : Bool,
    ((va && (!vb) && vc && (!vd) && ((!vc) || ve)) && (vg && (!vb))) = true := by
  exact ⟨true, false, true, false, true, true, by decide⟩

-- Round 2. Set the trace premise to ((c ∧ ¬f) → e).

theorem r2_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve)) = true := by
  exact ⟨true, false, true, false, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve)) && (!(vc && (vd ==
      ve)))) = true := by
  exact ⟨true, false, true, false, true, false, by decide⟩

theorem r2_original_excluded (va vb vc vd ve vf : Bool) :
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve)) && (!(vc && ((!vd) ||
      ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r2_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve)) && ((va && (!vb)) && (vc
      && ((!vd) && (!ve))))) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

theorem r2_probe2_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve)) && (vg && (!vb))) = true := by
  exact ⟨true, false, true, false, true, false, true, by decide⟩

-- Round 3. Set the walkway premise to f.

theorem r3_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf) && (!(vc && (vd ==
      ve)))) = true := by
  exact ⟨true, false, true, false, true, true, by decide⟩

theorem r3_original_excluded (va vb vc vd ve vf : Bool) :
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf) && (!(vc && ((!vd)
      || ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r3_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf) && ((va && (!vb))
      && (vc && ((!vd) && (!ve))))) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

theorem r3_probe2_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf) && (vg && (!vb))) = true := by
  exact ⟨true, false, true, false, false, true, true, by decide⟩

-- Round 4. Set the clean premise to (f → ¬e).

theorem r4_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve))) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd ve vf : Bool) :
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) ||
      (!ve))) && (!(vc && (vd == ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r4_original_excluded (va vb vc vd ve vf : Bool) :
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) ||
      (!ve))) && (!(vc && ((!vd) || ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r4_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) ||
      (!ve))) && ((va && (!vb)) && (vc && ((!vd) && (!ve))))) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

theorem r4_probe2_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) ||
      (!ve))) && (vg && (!vb))) = true := by
  exact ⟨true, false, true, false, false, true, true, by decide⟩

-- Round 5. Test the goal (b ∧ c).

theorem r5_premises_witness : ∃ va vb vc vd ve vf : Bool,
    (va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve))) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) ||
      (!ve))) && (!(vb && vc))) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

theorem r5_original_excluded (va vb vc vd ve vf : Bool) :
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) ||
      (!ve))) && (!(vc && ((!vd) || ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r5_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) ||
      (!ve))) && ((va && (!vb)) && (vc && ((!vd) && (!ve))))) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

theorem r5_probe2_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && (!vb) && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) ||
      (!ve))) && (vg && (!vb))) = true := by
  exact ⟨true, false, true, false, false, true, true, by decide⟩

-- Round 6. Remove the empty premise.

theorem r6_premises_witness : ∃ va vc vd ve vf : Bool,
    (va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve))) = true := by
  exact ⟨true, true, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve))) &&
      (!(vb && vc))) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

theorem r6_original_excluded (va vc vd ve vf : Bool) :
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve))) &&
      (!(vc && ((!vd) || ve)))) = false := by
  first
  | grind
  | (revert va vc vd ve vf; decide +kernel)

theorem r6_probe1_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve))) && ((va
      && (!vb)) && (vc && ((!vd) && (!ve))))) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

theorem r6_probe2_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve))) && (vg
      && (!vb))) = true := by
  exact ⟨true, false, true, false, false, true, true, by decide⟩

-- Round 7. Set the standpoint premise to (g → b).

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg)
      || vb)) = true := by
  exact ⟨true, false, true, false, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) &&
      ((!vg) || vb)) && (!(vb && vc))) = true := by
  exact ⟨true, false, true, false, false, true, false, by decide⟩

theorem r7_original_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) &&
      ((!vg) || vb)) && (!(vc && ((!vd) || ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r7_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) &&
      ((!vg) || vb)) && ((va && (!vb)) && (vc && ((!vd) && (!ve))))) = true := by
  exact ⟨true, false, true, false, false, true, false, by decide⟩

theorem r7_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) &&
      ((!vg) || vb)) && (vg && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 8. Set the import premise to (a → g).

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg)
      || vb) && ((!va) || vg)) = true := by
  exact ⟨true, true, true, false, false, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) &&
      ((!vg) || vb) && ((!va) || vg)) && (!(vb && vc))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r8_original_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) &&
      ((!vg) || vb) && ((!va) || vg)) && (!(vc && ((!vd) || ve)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r8_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) &&
      ((!vg) || vb) && ((!va) || vg)) && ((va && (!vb)) && (vc && ((!vd) && (!ve))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && vc && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) &&
      ((!vg) || vb) && ((!va) || vg)) && (vg && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 9. Remove the second premise.

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || vg)) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || vg)) && (!(vb && vc))) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem r9_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || vg)) && (!(vc && ((!vd) || ve)))) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem r9_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || vg)) && ((va && (!vb)) && (vc && ((!vd) && (!ve))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || vg)) && (vg && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 10. Test the goal b.

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || vg)) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || vg)) && (!vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r10_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || vg)) && (!(vc && ((!vd) || ve)))) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem r10_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || vg)) && ((va && (!vb)) && (vc && ((!vd) && (!ve))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || vg)) && (vg && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 11. Set the import premise to (a → (g ∨ c)).

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || (vg || vc))) = true := by
  exact ⟨true, false, true, false, false, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || (vg || vc))) && (!vb)) = true := by
  exact ⟨true, false, true, false, false, true, false, by decide⟩

theorem r11_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || (vg || vc))) && (!(vc && ((!vd) || ve)))) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem r11_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || (vg || vc))) && ((va && (!vb)) && (vc && ((!vd) && (!ve))))) = true := by
  exact ⟨true, false, true, false, false, true, false, by decide⟩

theorem r11_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((va && (!vd) && ((!(vc && (!vf))) || ve) && vf && ((!vf) || (!ve)) && ((!vg) ||
      vb) && ((!va) || (vg || vc))) && (vg && (!vb))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vc vd ve : Bool,
    ((vc && ((!vd) || ve))) = true := by
  exact ⟨true, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd ve : Bool,
    (((va && (!vb)) && (vc && ((!vd) && (!ve))))) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem p2_possible : ∃ vb vg : Bool,
    ((!(vg && (!vb)))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vd ve : Bool,
    ((vc && ((!vd) || ve)) && ((va && (!vb)) && (vc && ((!vd) && (!ve))))) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem g_p2_possible : ∃ vb vc vd ve vg : Bool,
    ((vc && ((!vd) || ve)) && (!(vg && (!vb)))) = true := by
  exact ⟨false, true, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd ve vg : Bool,
    ((!(vg && (!vb))) && ((va && (!vb)) && (vc && ((!vd) && (!ve))))) = true := by
  exact ⟨true, false, true, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vd ve vg : Bool,
    ((vc && ((!vd) || ve)) && (!(vg && (!vb))) && ((va && (!vb)) && (vc && ((!vd) &&
      (!ve))))) = true := by
  exact ⟨true, false, true, false, false, false, by decide⟩

end Philosophy.Tests.Boolean.MasterArgument
