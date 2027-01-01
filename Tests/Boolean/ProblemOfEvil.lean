module

import Init

/-!
# Mackie and Walton · The logical problem of evil

Does every way of preventing suffering sacrifice the same greater good?

A and B are feasible preventions of one suffering. Each may lose either of two stipulated
greater goods. A third prevention C preserves both but may introduce equally serious suffering.
Other costs are held fixed.

## Boolean variables

* `va` — A loses first good
* `vb` — A loses second
* `vc` — B loses first
* `vd` — B loses second
* `vf` — C feasible
* `vh` — C carries rival suffering
* `vn` — rival suffering newly introduced

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* menu — `¬f`
* costA — `(a ∨ b)`
* costB — `(c ∨ d)`
* new — `n → h`

Initial goal G — `((a ∧ c) ∨ (b ∧ d))`

* P1 (allow) — `((a ∧ ¬b) ∧ (¬c ∧ d))`
* P2 (allow) — `(f ∧ (h ∧ ¬n))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ProblemOfEvil

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd vf vh vn : Bool,
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh)) && (!((va && vc) || (vb &&
      vd)))) = true := by
  exact ⟨false, true, true, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd vf vh vn : Bool,
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh)) && ((va && (!vb)) && ((!vc)
      && vd))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r0_probe2_excluded (va vb vc vd vf vh vn : Bool) :
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh)) && (vf && (vh && (!vn)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

-- Round 1. Set the split premise to (a ∧ d).

theorem r1_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd)) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd vf vh vn : Bool,
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd)) && (!((va &&
      vc) || (vb && vd)))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd vf vh vn : Bool,
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd)) && ((va &&
      (!vb)) && ((!vc) && vd))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r1_probe2_excluded (va vb vc vd vf vh vn : Bool) :
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd)) && (vf && (vh
      && (!vn)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

-- Round 2. Set the overlap premise to (¬b ∧ ¬c).

theorem r2_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd vf vh vn : Bool,
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd vf vh vn : Bool,
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && ((va && (!vb)) && ((!vc) && vd))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r2_probe2_excluded (va vb vc vd vf vh vn : Bool) :
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && (vf && (vh && (!vn)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

-- Round 3. Test the goal (((a ∨ b) ∧ (c ∨ d)) ∧ (f → (h ∧ n))).

theorem r3_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd vf vh vn : Bool) :
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && (!(((va || vb) && (vc || vd)) && ((!vf) || (vh && vn))))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r3_original_witness : ∃ va vb vc vd vf vh vn : Bool,
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ va vb vc vd vf vh vn : Bool,
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && ((va && (!vb)) && ((!vc) && vd))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r3_probe2_excluded (va vb vc vd vf vh vn : Bool) :
    (((!vf) && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && (vf && (vh && (!vn)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

-- Round 4. Set the menu premise to f.

theorem r4_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    (vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && (!(((va || vb) && (vc || vd)) && ((!vf) || (vh && vn))))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r4_original_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r4_probe1_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && ((va && (!vb)) && ((!vc) && vd))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r4_probe2_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc))) && (vf && (vh && (!vn)))) = true := by
  exact ⟨true, false, false, true, true, true, false, by decide⟩

-- Round 5. Set the price premise to h.

theorem r5_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    (vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && (!vc))
      && vh) = true := by
  exact ⟨true, false, false, true, true, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh) && (!(((va || vb) && (vc || vd)) && ((!vf) || (vh && vn))))) = true := by
  exact ⟨true, false, false, true, true, true, false, by decide⟩

theorem r5_original_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh) && (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨true, false, false, true, true, true, false, by decide⟩

theorem r5_probe1_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh) && ((va && (!vb)) && ((!vc) && vd))) = true := by
  exact ⟨true, false, false, true, true, true, false, by decide⟩

theorem r5_probe2_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh) && (vf && (vh && (!vn)))) = true := by
  exact ⟨true, false, false, true, true, true, false, by decide⟩

-- Round 6. Set the marginal premise to n.

theorem r6_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    (vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && (!vc))
      && vh && vn) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r6_conclusion_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh && vn) && (!(((va || vb) && (vc || vd)) && ((!vf) || (vh && vn))))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r6_original_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh && vn) && (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r6_probe1_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh && vn) && ((va && (!vb)) && ((!vc) && vd))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r6_probe2_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh && vn) && (vf && (vh && (!vn)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

-- Round 7. Test the goal (((a ∧ c) ∨ (b ∧ d)) ∧ (f → (h ∧ n))).

theorem r7_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    (vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && (!vc))
      && vh && vn) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh && vn) && (!(((va && vc) || (vb && vd)) && ((!vf) || (vh && vn))))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r7_original_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh && vn) && (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r7_probe1_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh && vn) && ((va && (!vb)) && ((!vc) && vd))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r7_probe2_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) &&
      (!vc)) && vh && vn) && (vf && (vh && (!vn)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

-- Round 8. Set the overlap premise to (¬b ∧ c).

theorem r8_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    (vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc) &&
      vh && vn) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && vh && vn) && (!(((va && vc) || (vb && vd)) && ((!vf) || (vh && vn))))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r8_original_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && vh && vn) && (!((va && vc) || (vb && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r8_probe1_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && vh && vn) && ((va && (!vb)) && ((!vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && vh && vn) && (vf && (vh && (!vn)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

-- Round 9. Remove the marginal premise.

theorem r9_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    (vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc) &&
      vh) = true := by
  exact ⟨true, false, true, true, true, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && vh) && (!(((va && vc) || (vb && vd)) && ((!vf) || (vh && vn))))) = true := by
  exact ⟨true, false, true, true, true, true, false, by decide⟩

theorem r9_original_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && vh) && (!((va && vc) || (vb && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r9_probe1_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && vh) && ((va && (!vb)) && ((!vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r9_probe2_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && vh) && (vf && (vh && (!vn)))) = true := by
  exact ⟨true, false, true, true, true, true, false, by decide⟩

-- Round 10. Set the price premise to ¬h.

theorem r10_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    (vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc) &&
      (!vh)) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && (!vh)) && (!(((va && vc) || (vb && vd)) && ((!vf) || (vh && vn))))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r10_original_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && (!vh)) && (!((va && vc) || (vb && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r10_probe1_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && (!vh)) && ((va && (!vb)) && ((!vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && (!vh)) && (vf && (vh && (!vn)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

-- Round 11. Test the goal (((a ∨ b) ∧ (c ∨ d)) ∧ (f → (h ∧ n))).

theorem r11_premises_witness : ∃ va vb vc vd vf vh vn : Bool,
    (vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc) &&
      (!vh)) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd vf vh vn : Bool,
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && (!vh)) && (!(((va || vb) && (vc || vd)) && ((!vf) || (vh && vn))))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r11_original_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && (!vh)) && (!((va && vc) || (vb && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r11_probe1_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && (!vh)) && ((va && (!vb)) && ((!vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd vf vh vn : Bool) :
    ((vf && (va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc)
      && (!vh)) && (vf && (vh && (!vn)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

-- Round 12. Remove the menu premise.

theorem r12_premises_witness : ∃ va vb vc vd vh vn : Bool,
    ((va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc) &&
      (!vh)) = true := by
  exact ⟨true, false, true, true, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vc vd vf vh vn : Bool,
    (((va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc) &&
      (!vh)) && (!(((va || vb) && (vc || vd)) && ((!vf) || (vh && vn))))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r12_original_excluded (va vb vc vd vh vn : Bool) :
    (((va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc) &&
      (!vh)) && (!((va && vc) || (vb && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd vh vn; decide +kernel)

theorem r12_probe1_excluded (va vb vc vd vh vn : Bool) :
    (((va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc) &&
      (!vh)) && ((va && (!vb)) && ((!vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vh vn; decide +kernel)

theorem r12_probe2_excluded (va vb vc vd vf vh vn : Bool) :
    (((va || vb) && (vc || vd) && ((!vn) || vh) && (va && vd) && ((!vb) && vc) &&
      (!vh)) && (vf && (vh && (!vn)))) = false := by
  first
  | grind
  | (revert va vb vc vd vf vh vn; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb vc vd : Bool,
    (((va && vc) || (vb && vd))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd : Bool,
    (((va && (!vb)) && ((!vc) && vd))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem p2_for_p2_possible : ∃ vf vh vn : Bool,
    ((vf && (vh && (!vn)))) = true := by
  exact ⟨true, true, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vc vd : Bool) :
    (((va && vc) || (vb && vd)) && ((va && (!vb)) && ((!vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd; decide +kernel)

theorem g_p2_for_p2_possible : ∃ va vb vc vd vf vh vn : Bool,
    (((va && vc) || (vb && vd)) && (vf && (vh && (!vn)))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd : Bool,
    (((va && (!vb)) && ((!vc) && vd))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem p1_p2_for_p2_possible : ∃ vf vh vn : Bool,
    ((vf && (vh && (!vn)))) = true := by
  exact ⟨true, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vc vd : Bool) :
    (((va && vc) || (vb && vd)) && ((va && (!vb)) && ((!vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd; decide +kernel)

theorem g_p1_p2_for_p2_possible : ∃ va vb vc vd vf vh vn : Bool,
    (((va && vc) || (vb && vd)) && (vf && (vh && (!vn)))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

end Philosophy.Tests.Boolean.ProblemOfEvil
