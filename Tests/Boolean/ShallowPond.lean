module

import Init

/-!
# Singer · The shallow pond

Does the donor owe a sixth pound before relief arrives?

£14 already covers fourteen of fifteen needs including my £5. Another pound is feasible and
within the cumulative allowance. One outsider promises the final unit. A late unit has no rescue
value. Payments occur as scheduled or default entirely. No recovery or discounting.

## Boolean variables

* `vg` — payment guaranteed
* `vs` — scheduled before deadline
* `va` — outsider actually pays
* `vt` — payment arrives in time
* `vh` — my extra pound reduces actual unmet need
* `vd` — sixth pound required
* `vf` — fair share cap imposed

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* delivery — `g → a`
* clock — `t ↔ (a ∧ s)`
* relief — `h ↔ ¬t`
* duty — `d ↔ (h ∧ ¬f)`
* uncapped — `¬f`

Initial goal G — `¬d`

* P1 (allow) — `(g ∧ ¬s) ∧ ((h ∧ d) ∧ ¬f)`
* P2 (forbid) — `(g ∧ s) ∧ d`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ShallowPond

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf)) = true := by
  exact ⟨false, true, true, true, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf)) && (!(!vd))) = true := by
  exact ⟨false, false, false, false, true, true, false, by decide⟩

theorem r0_probe1_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf)) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r0_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf)) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 1. Set the promise premise to s.

theorem r1_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && vs) = true := by
  exact ⟨false, true, true, true, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && vs) && (!(!vd))) = true := by
  exact ⟨false, true, false, false, true, true, false, by decide⟩

theorem r1_probe1_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && vs) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r1_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && vs) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 2. Set the guarantee premise to g.

theorem r2_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && vs && vg) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r2_conclusion_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && vs && vg) && (!(!vd))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r2_probe1_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && vs && vg) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r2_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && vs && vg) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 3. Set the promise premise to ¬s.

theorem r3_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && (!vs) && vg) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && (!vs) && vg) && (!(!vd))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r3_probe1_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && (!vs) && vg) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r3_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && (!vs) && vg) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 4. Test the goal d.

theorem r4_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && (!vs) && vg) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r4_conclusion_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && (!vs) && vg) && (!vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r4_original_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && (!vs) && vg) && (!(!vd))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r4_probe1_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && (!vs) && vg) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r4_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf) && (!vs) && vg) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 5. Remove the uncapped premise.

theorem r5_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg) && (!vd)) = true := by
  exact ⟨true, false, true, false, true, false, true, by decide⟩

theorem r5_original_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg) && (!(!vd))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r5_probe1_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r5_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 6. Set the cap premise to f.

theorem r6_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg && vf) = true := by
  exact ⟨true, false, true, false, true, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg && vf) && (!vd)) = true := by
  exact ⟨true, false, true, false, true, false, true, by decide⟩

theorem r6_original_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg && vf) && (!(!vd))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r6_probe1_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg && vf) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r6_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg && vf) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 7. Test the goal h ∧ ¬d.

theorem r7_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg && vf) = true := by
  exact ⟨true, false, true, false, true, false, true, by decide⟩

theorem r7_conclusion_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg && vf) && (!(vh && (!vd)))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r7_original_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg && vf) && (!(!vd))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r7_probe1_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg && vf) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r7_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vs) && vg && vf) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 8. Remove the promise premise.

theorem r8_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      vg && vf) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r8_conclusion_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      vg && vf) && (!(vh && (!vd)))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r8_original_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      vg && vf) && (!(!vd))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r8_probe1_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      vg && vf) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r8_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      vg && vf) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 9. Remove the guarantee premise.

theorem r9_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      vf) = true := by
  exact ⟨false, true, true, true, false, false, true, by decide⟩

theorem r9_conclusion_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      vf) && (!(vh && (!vd)))) = true := by
  exact ⟨false, true, true, true, false, false, true, by decide⟩

theorem r9_original_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      vf) && (!(!vd))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r9_probe1_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      vf) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r9_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      vf) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 10. Set the cap premise to ¬f.

theorem r10_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf)) = true := by
  exact ⟨false, true, true, true, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf)) && (!(vh && (!vd)))) = true := by
  exact ⟨false, true, true, true, false, false, false, by decide⟩

theorem r10_original_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf)) && (!(!vd))) = true := by
  exact ⟨false, false, false, false, true, true, false, by decide⟩

theorem r10_probe1_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf)) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r10_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == (vh && (!vf))) &&
      (!vf)) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 11. Set the duty premise to d ↔ (¬(g ∧ s) ∧ ¬f).

theorem r11_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && (!(vh && (!vd)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r11_original_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && (!(!vd))) = true := by
  exact ⟨false, true, true, true, false, true, false, by decide⟩

theorem r11_probe1_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r11_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 12. Test the goal h → d.

theorem r12_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r12_conclusion_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && (!((!vh) || vd))) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

theorem r12_original_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && (!(!vd))) = true := by
  exact ⟨false, true, true, true, false, true, false, by decide⟩

theorem r12_probe1_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r12_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Round 13. Test the goal h ↔ d.

theorem r13_premises_witness : ∃ vg vs va vt vh vd vf : Bool,
    (((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r13_conclusion_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && (!(vh == vd))) = true := by
  exact ⟨false, true, true, true, false, true, false, by decide⟩

theorem r13_original_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && (!(!vd))) = true := by
  exact ⟨false, true, true, true, false, true, false, by decide⟩

theorem r13_probe1_witness : ∃ vg vs va vt vh vd vf : Bool,
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r13_probe2_excluded (vg vs va vt vh vd vf : Bool) :
    ((((!vg) || va) && (vt == (va && vs)) && (vh == (!vt)) && (vd == ((!(vg && vs)) &&
      (!vf))) && (!vf)) && ((vg && vs) && vd)) = false := by
  first
  | grind
  | (revert vg vs va vt vh vd vf; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vd : Bool,
    ((!vd)) = true := by
  exact ⟨false, by decide⟩

theorem p1_for_p1_possible : ∃ vg vs vh vd vf : Bool,
    (((vg && (!vs)) && ((vh && vd) && (!vf)))) = true := by
  exact ⟨true, false, true, true, false, by decide⟩

theorem p2_possible : ∃ vg vs vd : Bool,
    ((!((vg && vs) && vd))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vg vs vh vd vf : Bool) :
    ((!vd) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = false := by
  first
  | grind
  | (revert vg vs vh vd vf; decide +kernel)

theorem g_p2_possible : ∃ vg vs vd : Bool,
    ((!vd) && (!((vg && vs) && vd))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vg vs vh vd vf : Bool,
    ((!((vg && vs) && vd)) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = true := by
  exact ⟨true, false, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vg vs vh vd vf : Bool) :
    ((!vd) && (!((vg && vs) && vd)) && ((vg && (!vs)) && ((vh && vd) && (!vf)))) = false := by
  first
  | grind
  | (revert vg vs vh vd vf; decide +kernel)

end Philosophy.Tests.Boolean.ShallowPond
