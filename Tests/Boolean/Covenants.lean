module

import Init

/-!
# Hobbes · Covenants and the sword

Does a rational option to breach release the grain supplier?

One exchange. Honor is weakly optimal. A tie also admits breach. Release means one proposed
fear-based excuse for the first mover only.

## Boolean variables

* `vt` — penalty and lost support exactly match temptation
* `vb` — breach is a best reply
* `vn` — adverse evidence emerged after agreement
* `vg` — the warning gives prima facie grounds for fear before considering protection
* `vp` — both performances still lie ahead
* `ve` — effective protection against default is in place
* `vf` — the supplier can invoke the fear excuse
* `va` — delivery wins on average

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* payoffs — `b ↔ t`
* margin — `t`
* timing — `p`
* protection — `¬e`
* excuse — `f ↔ (p ∧ (g ∧ ¬e))`

Initial goal G — `f`

* P1 (allow) — `(b ∧ a) ∧ (p ∧ ¬n)`
* P2 (forbid) — `f ∧ ¬n`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Covenants

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vt vb vg vp ve vf : Bool,
    ((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (!ve))))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vt vb vg vp ve vf : Bool,
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (!ve))))) && (!vf)) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

theorem r0_probe1_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (!ve))))) && ((vb && va)
      && (vp && (!vn)))) = true := by
  exact ⟨true, true, false, false, true, false, false, true, by decide⟩

theorem r0_probe2_witness : ∃ vt vb vn vg vp ve vf : Bool,
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (!ve))))) && (vf &&
      (!vn))) = true := by
  exact ⟨true, true, false, true, true, false, true, by decide⟩

-- Round 1. Set the danger premise to b → g.

theorem r1_premises_witness : ∃ vt vb vg vp ve vf : Bool,
    ((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (!ve)))) && ((!vb) ||
      vg)) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

theorem r1_conclusion_excluded (vt vb vg vp ve vf : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (!ve)))) && ((!vb) ||
      vg)) && (!vf)) = false := by
  first
  | grind
  | (revert vt vb vg vp ve vf; decide +kernel)

theorem r1_probe1_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (!ve)))) && ((!vb) ||
      vg)) && ((vb && va) && (vp && (!vn)))) = true := by
  exact ⟨true, true, false, true, true, false, true, true, by decide⟩

theorem r1_probe2_witness : ∃ vt vb vn vg vp ve vf : Bool,
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (!ve)))) && ((!vb) ||
      vg)) && (vf && (!vn))) = true := by
  exact ⟨true, true, false, true, true, false, true, by decide⟩

-- Round 2. Set the excuse premise to f ↔ (p ∧ (g ∧ (n ∧ ¬e))).

theorem r2_premises_witness : ∃ vt vb vn vg vp ve vf : Bool,
    ((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg)) = true := by
  exact ⟨true, true, false, true, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vt vb vn vg vp ve vf : Bool,
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg)) && (!vf)) = true := by
  exact ⟨true, true, false, true, true, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg)) && ((vb && va) && (vp && (!vn)))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r2_probe2_excluded (vt vb vn vg vp ve vf : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg)) && (vf && (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf; decide +kernel)

-- Round 3. Set the odds premise to ¬a.

theorem r3_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg) && (!va)) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg) && (!va)) && (!vf)) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r3_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg) && (!va)) && ((vb && va) && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r3_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg) && (!va)) && (vf && (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 4. Set the news premise to n.

theorem r4_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg) && (!va) && vn) = true := by
  exact ⟨true, true, true, true, true, false, true, false, by decide⟩

theorem r4_conclusion_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg) && (!va) && vn) && (!vf)) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r4_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg) && (!va) && vn) && ((vb && va) && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r4_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      ((!vb) || vg) && (!va) && vn) && (vf && (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 5. Remove the danger premise.

theorem r5_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va)
      && vn) = true := by
  exact ⟨true, true, true, false, true, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      (!va) && vn) && (!vf)) = true := by
  exact ⟨true, true, true, false, true, false, false, false, by decide⟩

theorem r5_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      (!va) && vn) && ((vb && va) && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r5_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      (!va) && vn) && (vf && (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 6. Test the goal g → f.

theorem r6_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va)
      && vn) = true := by
  exact ⟨true, true, true, false, true, false, false, false, by decide⟩

theorem r6_conclusion_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      (!va) && vn) && (!((!vg) || vf))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r6_original_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      (!va) && vn) && (!vf)) = true := by
  exact ⟨true, true, true, false, true, false, false, false, by decide⟩

theorem r6_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      (!va) && vn) && ((vb && va) && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r6_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && vp && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) &&
      (!va) && vn) && (vf && (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 7. Remove the timing premise.

theorem r7_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && vt && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) &&
      vn) = true := by
  exact ⟨true, true, true, false, false, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) &&
      vn) && (!((!vg) || vf))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r7_original_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) &&
      vn) && (!vf)) = true := by
  exact ⟨true, true, true, false, false, false, false, false, by decide⟩

theorem r7_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) &&
      vn) && ((vb && va) && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r7_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) &&
      vn) && (vf && (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 8. Test the goal (p ∧ g) → f.

theorem r8_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && vt && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) &&
      vn) = true := by
  exact ⟨true, true, true, false, false, false, false, false, by decide⟩

theorem r8_conclusion_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) &&
      vn) && (!((!(vp && vg)) || vf))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r8_original_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) &&
      vn) && (!vf)) = true := by
  exact ⟨true, true, true, false, false, false, false, false, by decide⟩

theorem r8_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) &&
      vn) && ((vb && va) && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r8_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && (!ve) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) &&
      vn) && (vf && (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 9. Remove the protection premise.

theorem r9_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && vt && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) = true := by
  exact ⟨true, true, true, false, false, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) &&
      (!((!(vp && vg)) || vf))) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r9_original_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) &&
      (!vf)) = true := by
  exact ⟨true, true, true, false, false, false, false, false, by decide⟩

theorem r9_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) &&
      ((vb && va) && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r9_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) && (vf
      && (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 10. Test the goal f → b.

theorem r10_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && vt && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) = true := by
  exact ⟨true, true, true, false, false, false, false, false, by decide⟩

theorem r10_conclusion_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) &&
      (!((!vf) || vb))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r10_original_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && vt && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) &&
      (!vf)) = true := by
  exact ⟨true, true, true, false, false, false, false, false, by decide⟩

theorem r10_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) &&
      ((vb && va) && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r10_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && vt && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) && (vf
      && (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 11. Remove the margin premise.

theorem r11_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) && (!((!vf)
      || vb))) = true := by
  exact ⟨false, false, true, true, true, false, true, false, by decide⟩

theorem r11_original_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) && (!vf)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r11_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) && ((vb &&
      va) && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r11_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && (!va) && vn) && (vf &&
      (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 12. Set the odds premise to a.

theorem r12_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va && vn) = true := by
  exact ⟨false, false, true, false, false, false, false, true, by decide⟩

theorem r12_conclusion_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va && vn) && (!((!vf) ||
      vb))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r12_original_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va && vn) && (!vf)) = true := by
  exact ⟨false, false, true, false, false, false, false, true, by decide⟩

theorem r12_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va && vn) && ((vb && va)
      && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r12_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va && vn) && (vf &&
      (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 13. Test the goal f → (n ∧ (p ∧ ¬e)).

theorem r13_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va && vn) = true := by
  exact ⟨false, false, true, false, false, false, false, true, by decide⟩

theorem r13_conclusion_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va && vn) && (!((!vf) ||
      (vn && (vp && (!ve)))))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r13_original_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va && vn) && (!vf)) = true := by
  exact ⟨false, false, true, false, false, false, false, true, by decide⟩

theorem r13_probe1_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va && vn) && ((vb && va)
      && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r13_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va && vn) && (vf &&
      (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Round 14. Remove the news premise.

theorem r14_premises_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    ((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va) = true := by
  exact ⟨false, false, false, false, false, false, false, true, by decide⟩

theorem r14_conclusion_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va) && (!((!vf) || (vn &&
      (vp && (!ve)))))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

theorem r14_original_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va) && (!vf)) = true := by
  exact ⟨false, false, false, false, false, false, false, true, by decide⟩

theorem r14_probe1_witness : ∃ vt vb vn vg vp ve vf va : Bool,
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va) && ((vb && va) && (vp
      && (!vn)))) = true := by
  exact ⟨true, true, false, false, true, false, false, true, by decide⟩

theorem r14_probe2_excluded (vt vb vn vg vp ve vf va : Bool) :
    (((vb == vt) && (vf == (vp && (vg && (vn && (!ve))))) && va) && (vf && (!vn))) = false := by
  first
  | grind
  | (revert vt vb vn vg vp ve vf va; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vf : Bool,
    (vf) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vb vn vp va : Bool,
    (((vb && va) && (vp && (!vn)))) = true := by
  exact ⟨true, false, true, true, by decide⟩

theorem p2_possible : ∃ vn vf : Bool,
    ((!(vf && (!vn)))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vb vn vp vf va : Bool,
    (vf && ((vb && va) && (vp && (!vn)))) = true := by
  exact ⟨true, false, true, true, true, by decide⟩

theorem g_p2_possible : ∃ vn vf : Bool,
    (vf && (!(vf && (!vn)))) = true := by
  exact ⟨true, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vb vn vp vf va : Bool,
    ((!(vf && (!vn))) && ((vb && va) && (vp && (!vn)))) = true := by
  exact ⟨true, false, true, false, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vb vn vp vf va : Bool) :
    (vf && (!(vf && (!vn))) && ((vb && va) && (vp && (!vn)))) = false := by
  first
  | grind
  | (revert vb vn vp vf va; decide +kernel)

end Philosophy.Tests.Boolean.Covenants
