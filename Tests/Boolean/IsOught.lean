module

import Init

/-!
# Hume · The is–ought gap

Does disabling oneself change which obligation survives?

A valid promise was made when performance was possible. At its deadline performance is
impossible through accident or deliberate evasion. Alternative repair remains possible. The
rules below are candidate standards.

## Boolean variables

* `vd` — disabling was deliberate
* `vc` — promisee retains claim
* `vo` — performance due now
* `va` — can perform now
* `vb` — blame for earlier disabling
* `vr` — repair due
* `vf` — performance forbidden
* `vs` — promisee has released claim

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* deadline — `¬a`
* claim — `c ↔ ¬s`
* release — `¬s`
* practical — `o → a`
* consistency — `o → ¬f`
* history — `¬d`

Initial goal G — `¬o`

* P1 (allow) — `((c ∧ ¬a) ∧ ((¬o ∧ ¬f) ∧ r))`
* P2 (forbid) — `((d ∧ ¬a) ∧ o)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.IsOught

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vd vc vo va vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd)) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r0_conclusion_excluded (vd vc vo va vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd))
      && (!(!vo))) = false := by
  first
  | grind
  | (revert vd vc vo va vf vs; decide +kernel)

theorem r0_probe1_witness : ∃ vd vc vo va vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd))
      && ((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨false, true, false, false, true, false, false, by decide⟩

theorem r0_probe2_excluded (vd vc vo va vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd))
      && ((vd && (!va)) && vo)) = false := by
  first
  | grind
  | (revert vd vc vo va vf vs; decide +kernel)

-- Round 1. Test the goal (¬o ∧ f).

theorem r1_premises_witness : ∃ vd vc vo va vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd)) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vd vc vo va vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd))
      && (!((!vo) && vf))) = true := by
  exact ⟨false, true, false, false, false, false, by decide⟩

theorem r1_original_excluded (vd vc vo va vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd))
      && (!(!vo))) = false := by
  first
  | grind
  | (revert vd vc vo va vf vs; decide +kernel)

theorem r1_probe1_witness : ∃ vd vc vo va vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd))
      && ((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨false, true, false, false, true, false, false, by decide⟩

theorem r1_probe2_excluded (vd vc vo va vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd))
      && ((vd && (!va)) && vo)) = false := by
  first
  | grind
  | (revert vd vc vo va vf vs; decide +kernel)

-- Round 2. Set the history premise to d.

theorem r2_premises_witness : ∃ vd vc vo va vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd) = true := by
  exact ⟨true, true, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vd vc vo va vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd) &&
      (!((!vo) && vf))) = true := by
  exact ⟨true, true, false, false, false, false, by decide⟩

theorem r2_original_excluded (vd vc vo va vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd) &&
      (!(!vo))) = false := by
  first
  | grind
  | (revert vd vc vo va vf vs; decide +kernel)

theorem r2_probe1_witness : ∃ vd vc vo va vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd) &&
      ((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r2_probe2_excluded (vd vc vo va vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd) &&
      ((vd && (!va)) && vo)) = false := by
  first
  | grind
  | (revert vd vc vo va vf vs; decide +kernel)

-- Round 3. Set the blame premise to b ↔ d.

theorem r3_premises_witness : ∃ vd vc vo va vb vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd && (vb
      == vd)) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vd vc vo va vb vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && (!((!vo) && vf))) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r3_original_excluded (vd vc vo va vb vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && (!(!vo))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vf vs; decide +kernel)

theorem r3_probe1_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && ((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r3_probe2_excluded (vd vc vo va vb vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && ((vd && (!va)) && vo)) = false := by
  first
  | grind
  | (revert vd vc vo va vb vf vs; decide +kernel)

-- Round 4. Test the goal ((¬o ∧ c) ∧ b).

theorem r4_premises_witness : ∃ vd vc vo va vb vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd && (vb
      == vd)) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r4_conclusion_excluded (vd vc vo va vb vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && (!(((!vo) && vc) && vb))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vf vs; decide +kernel)

theorem r4_original_excluded (vd vc vo va vb vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && (!(!vo))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vf vs; decide +kernel)

theorem r4_probe1_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && ((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r4_probe2_excluded (vd vc vo va vb vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && ((vd && (!va)) && vo)) = false := by
  first
  | grind
  | (revert vd vc vo va vb vf vs; decide +kernel)

-- Round 5. Test the goal ((¬o ∧ c) ∧ r).

theorem r5_premises_witness : ∃ vd vc vo va vb vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd && (vb
      == vd)) = true := by
  exact ⟨true, true, false, false, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && (!(((!vo) && vc) && vr))) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r5_original_excluded (vd vc vo va vb vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && (!(!vo))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vf vs; decide +kernel)

theorem r5_probe1_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && ((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r5_probe2_excluded (vd vc vo va vb vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd)) && ((vd && (!va)) && vo)) = false := by
  first
  | grind
  | (revert vd vc vo va vb vf vs; decide +kernel)

-- Round 6. Set the redress premise to ((c ∧ ¬a) ∧ b) → r.

theorem r6_premises_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd && (vb
      == vd) && ((!((vc && (!va)) && vb)) || vr)) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r6_conclusion_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd) && ((!((vc && (!va)) && vb)) || vr)) && (!(((!vo) && vc) && vr))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r6_original_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd) && ((!((vc && (!va)) && vb)) || vr)) && (!(!vo))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r6_probe1_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd) && ((!((vc && (!va)) && vb)) || vr)) && ((vc && (!va)) && (((!vo) &&
      (!vf)) && vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r6_probe2_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && vd &&
      (vb == vd) && ((!((vc && (!va)) && vb)) || vr)) && ((vd && (!va)) && vo)) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

-- Round 7. Set the history premise to ¬d.

theorem r7_premises_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd) &&
      (vb == vd) && ((!((vc && (!va)) && vb)) || vr)) = true := by
  exact ⟨false, true, false, false, false, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd) &&
      (vb == vd) && ((!((vc && (!va)) && vb)) || vr)) && (!(((!vo) && vc) && vr))) = true := by
  exact ⟨false, true, false, false, false, false, false, false, by decide⟩

theorem r7_original_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd) &&
      (vb == vd) && ((!((vc && (!va)) && vb)) || vr)) && (!(!vo))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r7_probe1_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd) &&
      (vb == vd) && ((!((vc && (!va)) && vb)) || vr)) && ((vc && (!va)) && (((!vo) &&
      (!vf)) && vr))) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r7_probe2_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd) &&
      (vb == vd) && ((!((vc && (!va)) && vb)) || vr)) && ((vd && (!va)) && vo)) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

-- Round 8. Set the redress premise to (c ∧ ¬a) → r.

theorem r8_premises_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd) &&
      (vb == vd) && ((!(vc && (!va))) || vr)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r8_conclusion_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd) &&
      (vb == vd) && ((!(vc && (!va))) || vr)) && (!(((!vo) && vc) && vr))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r8_original_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd) &&
      (vb == vd) && ((!(vc && (!va))) || vr)) && (!(!vo))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r8_probe1_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd) &&
      (vb == vd) && ((!(vc && (!va))) || vr)) && ((vc && (!va)) && (((!vo) && (!vf))
      && vr))) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r8_probe2_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (!vd) &&
      (vb == vd) && ((!(vc && (!va))) || vr)) && ((vd && (!va)) && vo)) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

-- Round 9. Remove the history premise.

theorem r9_premises_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (vb ==
      vd) && ((!(vc && (!va))) || vr)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r9_conclusion_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (vb ==
      vd) && ((!(vc && (!va))) || vr)) && (!(((!vo) && vc) && vr))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r9_original_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (vb ==
      vd) && ((!(vc && (!va))) || vr)) && (!(!vo))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r9_probe1_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (vb ==
      vd) && ((!(vc && (!va))) || vr)) && ((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r9_probe2_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || va) && ((!vo) || (!vf)) && (vb ==
      vd) && ((!(vc && (!va))) || vr)) && ((vd && (!va)) && vo)) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

-- Round 10. Set the practical premise to o → (a ∨ d).

theorem r10_premises_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr)) && (!(((!vo) && vc) && vr))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r10_original_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr)) && (!(!vo))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr)) && ((vc && (!va)) && (((!vo) && (!vf))
      && vr))) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r10_probe2_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr)) && ((vd && (!va)) && vo)) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

-- Round 11. Set the history premise to d.

theorem r11_premises_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd) && (!(((!vo) && vc) && vr))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r11_original_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd) && (!(!vo))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r11_probe1_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd) && ((vc && (!va)) && (((!vo) &&
      (!vf)) && vr))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r11_probe2_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd) && ((vd && (!va)) && vo)) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

-- Round 12. Set the strict premise to (c ∧ d) → o.

theorem r12_premises_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) &&
      (!(((!vo) && vc) && vr))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r12_original_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) &&
      (!(!vo))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r12_probe1_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) && ((vc
      && (!va)) && (((!vo) && (!vf)) && vr))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r12_probe2_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) && ((vd
      && (!va)) && vo)) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

-- Round 13. Test the goal ((o ∧ b) ∧ r).

theorem r13_premises_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    ((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r13_conclusion_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) && (!((vo
      && vb) && vr))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r13_original_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) &&
      (!(!vo))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r13_probe1_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) && ((vc
      && (!va)) && (((!vo) && (!vf)) && vr))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r13_probe2_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && (!vs) && ((!vo) || (va || vd)) && ((!vo) || (!vf)) &&
      (vb == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) && ((vd
      && (!va)) && vo)) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

-- Round 14. Set the release premise to s.

theorem r14_premises_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    ((!va) && (vc == (!vs)) && vs && ((!vo) || (va || vd)) && ((!vo) || (!vf)) && (vb
      == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) = true := by
  exact ⟨true, false, false, false, true, false, false, true, by decide⟩

theorem r14_conclusion_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && vs && ((!vo) || (va || vd)) && ((!vo) || (!vf)) && (vb
      == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) && (!((vo &&
      vb) && vr))) = true := by
  exact ⟨true, false, false, false, true, false, false, true, by decide⟩

theorem r14_original_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && vs && ((!vo) || (va || vd)) && ((!vo) || (!vf)) && (vb
      == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) && (!(!vo))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r14_probe1_excluded (vd vc vo va vb vr vf vs : Bool) :
    (((!va) && (vc == (!vs)) && vs && ((!vo) || (va || vd)) && ((!vo) || (!vf)) && (vb
      == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) && ((vc &&
      (!va)) && (((!vo) && (!vf)) && vr))) = false := by
  first
  | grind
  | (revert vd vc vo va vb vr vf vs; decide +kernel)

theorem r14_probe2_witness : ∃ vd vc vo va vb vr vf vs : Bool,
    (((!va) && (vc == (!vs)) && vs && ((!vo) || (va || vd)) && ((!vo) || (!vf)) && (vb
      == vd) && ((!(vc && (!va))) || vr) && vd && ((!(vc && vd)) || vo)) && ((vd &&
      (!va)) && vo)) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vo : Bool,
    ((!vo)) = true := by
  exact ⟨false, by decide⟩

theorem p1_for_p1_possible : ∃ vc vo va vr vf : Bool,
    (((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem p2_possible : ∃ vd vo va : Bool,
    ((!((vd && (!va)) && vo))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vc vo va vr vf : Bool,
    ((!vo) && ((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem g_p2_possible : ∃ vd vo va : Bool,
    ((!vo) && (!((vd && (!va)) && vo))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vd vc vo va vr vf : Bool,
    ((!((vd && (!va)) && vo)) && ((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨false, true, false, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vd vc vo va vr vf : Bool,
    ((!vo) && (!((vd && (!va)) && vo)) && ((vc && (!va)) && (((!vo) && (!vf)) && vr))) = true := by
  exact ⟨false, true, false, false, true, false, by decide⟩

end Philosophy.Tests.Boolean.IsOught
