module

import Init

/-!
# Williamson · The argument against luminosity

Whose threshold governs the first warm moment?

The subject believes at the final cold moment. At the next, warm moment confidence has barely
changed. A strict and a permissive standard classify outright belief there. Safety is necessary
only.

## Boolean variables

* `va` — strict standard counts warm belief
* `vb` — permissive standard counts warm belief
* `vc` — same basis across the change
* `vd` — attention at last cold moment
* `ve` — in position to know then
* `vf` — knows then
* `vg` — confidence difference within fine tolerance

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* ordered — `(a → b)`
* tie — `(¬a ∧ b)`
* basis — `c`
* small — `g`
* focus — `d`
* uptake — `((d ∧ e) → f)`
* position — `(f → e)`
* safety — `(f → ¬(c ∧ b))`

Initial goal G — `¬e`

* P1 (allow) — `((¬a ∧ ¬b) ∧ ((c ∧ g) ∧ f))`
* P2 (forbid) — `((a ∧ c) ∧ f)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Luminosity

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && vb)))) = true := by
  exact ⟨false, true, true, true, false, false, true, by decide⟩

theorem r0_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && vb)))) && (!(!ve))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r0_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && vb)))) && (((!va) && (!vb)) && ((vc && vg)
      && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r0_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && vb)))) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 1. Set the safety premise to (f → ¬(c ∧ a)).

theorem r1_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) = true := by
  exact ⟨false, true, true, true, false, false, true, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && (!(!ve))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r1_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && (((!va) && (!vb)) && ((vc && vg)
      && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r1_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 2. Test the goal e.

theorem r2_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) = true := by
  exact ⟨false, true, true, true, false, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && (!ve)) = true := by
  exact ⟨false, true, true, true, false, false, true, by decide⟩

theorem r2_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && (!(!ve))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r2_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && (((!va) && (!vb)) && ((vc && vg)
      && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r2_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 3. Test the goal (e ↔ f).

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) = true := by
  exact ⟨false, true, true, true, false, false, true, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && (!(ve == vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r3_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && (!(!ve))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r3_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && (((!va) && (!vb)) && ((vc && vg)
      && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r3_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && vd && ((!(vd && ve)) || vf) &&
      ((!vf) || ve) && ((!vf) || (!(vc && va)))) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 4. Remove the focus premise.

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && va)))) = true := by
  exact ⟨false, true, true, false, false, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && va)))) && (!(ve == vf))) = true := by
  exact ⟨false, true, true, false, true, false, true, by decide⟩

theorem r4_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && va)))) && (!(!ve))) = true := by
  exact ⟨false, true, true, false, true, false, true, by decide⟩

theorem r4_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && va)))) && (((!va) && (!vb)) && ((vc && vg) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r4_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && va)))) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 5. Set the safety premise to (f → ¬(c ∧ g)).

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && vg)))) = true := by
  exact ⟨false, true, true, false, false, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && vg)))) && (!(ve == vf))) = true := by
  exact ⟨false, true, true, false, true, false, true, by decide⟩

theorem r5_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && vg)))) && (!(!ve))) = true := by
  exact ⟨false, true, true, false, true, false, true, by decide⟩

theorem r5_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && vg)))) && (((!va) && (!vb)) && ((vc && vg) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r5_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && vg)))) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 6. Test the goal ¬e.

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && vg)))) = true := by
  exact ⟨false, true, true, false, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && vg)))) && (!(!ve))) = true := by
  exact ⟨false, true, true, false, true, false, true, by decide⟩

theorem r6_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && vg)))) && (((!va) && (!vb)) && ((vc && vg) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r6_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && ((!va) && vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) ||
      ve) && ((!vf) || (!(vc && vg)))) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 7. Remove the tie premise.

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!(vc && vg)))) = true := by
  exact ⟨false, false, true, false, false, false, true, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!(vc && vg)))) && (!(!ve))) = true := by
  exact ⟨false, false, true, false, true, false, true, by decide⟩

theorem r7_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!(vc && vg)))) && (((!va) && (!vb)) && ((vc && vg) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!(vc && vg)))) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 8. Set the focus premise to d.

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!(vc && vg))) && vd) = true := by
  exact ⟨false, false, true, true, false, false, true, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!(vc && vg))) && vd) && (!(!ve))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r8_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!(vc && vg))) && vd) && (((!va) && (!vb)) && ((vc && vg) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vc && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!(vc && vg))) && vd) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 9. Remove the basis premise.

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vc
      && vg))) && vd) = true := by
  exact ⟨false, false, false, true, false, false, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vc
      && vg))) && vd) && (!(!ve))) = true := by
  exact ⟨false, false, false, true, true, true, true, by decide⟩

theorem r9_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vc
      && vg))) && vd) && (((!va) && (!vb)) && ((vc && vg) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vc
      && vg))) && vd) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 10. Set the tie premise to a.

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vc
      && vg))) && vd && va) = true := by
  exact ⟨true, true, false, true, false, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vc
      && vg))) && vd && va) && (!(!ve))) = true := by
  exact ⟨true, true, false, true, true, true, true, by decide⟩

theorem r10_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vc
      && vg))) && vd && va) && (((!va) && (!vb)) && ((vc && vg) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vc
      && vg))) && vd && va) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 11. Set the safety premise to (f → ¬(b ∧ g)).

theorem r11_premises_witness : ∃ va vb vd ve vf vg : Bool,
    (((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vb
      && vg))) && vd && va) = true := by
  exact ⟨true, true, true, false, false, true, by decide⟩

theorem r11_conclusion_excluded (va vb vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vb
      && vg))) && vd && va) && (!(!ve))) = false := by
  first
  | grind
  | (revert va vb vd ve vf vg; decide +kernel)

theorem r11_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vb
      && vg))) && vd && va) && (((!va) && (!vb)) && ((vc && vg) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vb
      && vg))) && vd && va) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 12. Set the tie premise to ¬b.

theorem r12_premises_witness : ∃ va vb vd ve vf vg : Bool,
    (((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vb
      && vg))) && vd && (!vb)) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vd ve vf vg : Bool,
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vb
      && vg))) && vd && (!vb)) && (!(!ve))) = true := by
  exact ⟨false, false, true, true, true, true, by decide⟩

theorem r12_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vb
      && vg))) && vd && (!vb)) && (((!va) && (!vb)) && ((vc && vg) && vf))) = true := by
  exact ⟨false, false, true, true, true, true, true, by decide⟩

theorem r12_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!(vb
      && vg))) && vd && (!vb)) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 13. Set the safety premise to (f → ¬g).

theorem r13_premises_witness : ∃ va vb vd ve vf vg : Bool,
    (((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) || (!vg))
      && vd && (!vb)) = true := by
  exact ⟨false, false, true, false, false, true, by decide⟩

theorem r13_conclusion_excluded (va vb vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!vg)) && vd && (!vb)) && (!(!ve))) = false := by
  first
  | grind
  | (revert va vb vd ve vf vg; decide +kernel)

theorem r13_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!vg)) && vd && (!vb)) && (((!va) && (!vb)) && ((vc && vg) && vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r13_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!va) || vb) && vg && ((!(vd && ve)) || vf) && ((!vf) || ve) && ((!vf) ||
      (!vg)) && vd && (!vb)) && ((va && vc) && vf)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ ve : Bool,
    ((!ve)) = true := by
  exact ⟨false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vf vg : Bool,
    ((((!va) && (!vb)) && ((vc && vg) && vf))) = true := by
  exact ⟨false, false, true, true, true, by decide⟩

theorem p2_possible : ∃ va vc vf : Bool,
    ((!((va && vc) && vf))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc ve vf vg : Bool,
    ((!ve) && (((!va) && (!vb)) && ((vc && vg) && vf))) = true := by
  exact ⟨false, false, true, false, true, true, by decide⟩

theorem g_p2_possible : ∃ va vc ve vf : Bool,
    ((!ve) && (!((va && vc) && vf))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vf vg : Bool,
    ((!((va && vc) && vf)) && (((!va) && (!vb)) && ((vc && vg) && vf))) = true := by
  exact ⟨false, false, true, true, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc ve vf vg : Bool,
    ((!ve) && (!((va && vc) && vf)) && (((!va) && (!vb)) && ((vc && vg) && vf))) = true := by
  exact ⟨false, false, true, false, true, true, by decide⟩

end Philosophy.Tests.Boolean.Luminosity
