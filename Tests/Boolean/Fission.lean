module

import Init

/-!
# Parfit · Personal identity and fission

Can the death of the other recipient revise an earlier identity?

Two histories begin with the same equal double transplant. L lives in both. Only R dies later in
B. Identity bits record the assessor’s verdict about L at surgery. The model does not settle
metaphysical identity.

## Boolean variables

* `va` — L is sole eligible candidate counted in A
* `vb` — L is sole eligible candidate counted in B
* `vx` — L judged identical in A
* `vy` — L judged identical in B
* `vl` — L merits concern at surgery
* `vr` — R merits concern at surgery
* `vs` — independent original tie breaker favors L
* `vf` — the original surgical roster is available for consultation

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* roster — `(¬a ∧ b)`
* choice — `((x ↔ a) ∧ (y ↔ b))`
* care — `(l ∨ r)`

Initial goal G — `(x ↔ y)`

* P1 (allow) — `l ∧ r ∧ ¬s ∧ ¬x ∧ ¬y`
* P2 (forbid) — `¬s ∧ ¬a ∧ b ∧ ¬x ∧ y`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Fission

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vx vy vl vr : Bool,
    (((!va) && vb) && ((vx == va) && (vy == vb)) && (vl || vr)) = true := by
  exact ⟨false, true, false, true, true, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vx vy vl vr : Bool,
    ((((!va) && vb) && ((vx == va) && (vy == vb)) && (vl || vr)) && (!(vx == vy))) = true := by
  exact ⟨false, true, false, true, true, false, by decide⟩

theorem r0_probe1_excluded (va vb vx vy vl vr vs : Bool) :
    ((((!va) && vb) && ((vx == va) && (vy == vb)) && (vl || vr)) && ((((vl && vr) &&
      (!vs)) && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs; decide +kernel)

theorem r0_probe2_witness : ∃ va vb vx vy vl vr vs : Bool,
    ((((!va) && vb) && ((vx == va) && (vy == vb)) && (vl || vr)) && (((((!vs) &&
      (!va)) && vb) && (!vx)) && vy)) = true := by
  exact ⟨false, true, false, true, true, false, false, by decide⟩

-- Round 1. Set the care premise to ((l ∨ r) ∧ (l ↔ r)).

theorem r1_premises_witness : ∃ va vb vx vy vl vr : Bool,
    (((!va) && vb) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl == vr))) = true := by
  exact ⟨false, true, false, true, true, true, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vx vy vl vr : Bool,
    ((((!va) && vb) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl == vr))) &&
      (!(vx == vy))) = true := by
  exact ⟨false, true, false, true, true, true, by decide⟩

theorem r1_probe1_excluded (va vb vx vy vl vr vs : Bool) :
    ((((!va) && vb) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl == vr))) &&
      ((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs; decide +kernel)

theorem r1_probe2_witness : ∃ va vb vx vy vl vr vs : Bool,
    ((((!va) && vb) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl == vr))) &&
      (((((!vs) && (!va)) && vb) && (!vx)) && vy)) = true := by
  exact ⟨false, true, false, true, true, true, false, by decide⟩

-- Round 2. Test the goal ((l ∧ r) ∧ (x ↔ y)).

theorem r2_premises_witness : ∃ va vb vx vy vl vr : Bool,
    (((!va) && vb) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl == vr))) = true := by
  exact ⟨false, true, false, true, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vx vy vl vr : Bool,
    ((((!va) && vb) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl == vr))) &&
      (!((vl && vr) && (vx == vy)))) = true := by
  exact ⟨false, true, false, true, true, true, by decide⟩

theorem r2_original_witness : ∃ va vb vx vy vl vr : Bool,
    ((((!va) && vb) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl == vr))) &&
      (!(vx == vy))) = true := by
  exact ⟨false, true, false, true, true, true, by decide⟩

theorem r2_probe1_excluded (va vb vx vy vl vr vs : Bool) :
    ((((!va) && vb) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl == vr))) &&
      ((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs; decide +kernel)

theorem r2_probe2_witness : ∃ va vb vx vy vl vr vs : Bool,
    ((((!va) && vb) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl == vr))) &&
      (((((!vs) && (!va)) && vb) && (!vx)) && vy)) = true := by
  exact ⟨false, true, false, true, true, true, false, by decide⟩

-- Round 3. Set the choice premise to ((x ↔ (a ∨ s)) ∧ (y ↔ (b ∨ s))).

theorem r3_premises_witness : ∃ va vb vx vy vl vr vs : Bool,
    (((!va) && vb) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl || vr) && (vl
      == vr))) = true := by
  exact ⟨false, true, false, true, true, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vx vy vl vr vs : Bool,
    ((((!va) && vb) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl || vr) &&
      (vl == vr))) && (!((vl && vr) && (vx == vy)))) = true := by
  exact ⟨false, true, false, true, true, true, false, by decide⟩

theorem r3_original_witness : ∃ va vb vx vy vl vr vs : Bool,
    ((((!va) && vb) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl || vr) &&
      (vl == vr))) && (!(vx == vy))) = true := by
  exact ⟨false, true, false, true, true, true, false, by decide⟩

theorem r3_probe1_excluded (va vb vx vy vl vr vs : Bool) :
    ((((!va) && vb) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl || vr) &&
      (vl == vr))) && ((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs; decide +kernel)

theorem r3_probe2_witness : ∃ va vb vx vy vl vr vs : Bool,
    ((((!va) && vb) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl || vr) &&
      (vl == vr))) && (((((!vs) && (!va)) && vb) && (!vx)) && vy)) = true := by
  exact ⟨false, true, false, true, true, true, false, by decide⟩

-- Round 4. Set the roster premise to (¬a ∧ (b ↔ ¬f)).

theorem r4_premises_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    (((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl ||
      vr) && (vl == vr))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr))) && (!((vl && vr) && (vx == vy)))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r4_original_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr))) && (!(vx == vy))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r4_probe1_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr))) && ((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r4_probe2_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr))) && (((((!vs) && (!va)) && vb) && (!vx)) && vy)) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

-- Round 5. Set the archive premise to f.

theorem r5_premises_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    (((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl ||
      vr) && (vl == vr)) && vf) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r5_conclusion_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr)) && vf) && (!((vl && vr) && (vx == vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

theorem r5_original_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr)) && vf) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

theorem r5_probe1_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr)) && vf) && ((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r5_probe2_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr)) && vf) && (((((!vs) && (!va)) && vb) && (!vx)) && vy)) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

-- Round 6. Test the goal ((l ∧ r) ∧ (¬x ∧ ¬y)).

theorem r6_premises_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    (((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl ||
      vr) && (vl == vr)) && vf) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr)) && vf) && (!((vl && vr) && ((!vx) && (!vy))))) = true := by
  exact ⟨false, false, true, true, true, true, true, true, by decide⟩

theorem r6_original_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr)) && vf) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

theorem r6_probe1_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr)) && vf) && ((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r6_probe2_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == (va || vs)) && (vy == (vb || vs))) && ((vl
      || vr) && (vl == vr)) && vf) && (((((!vs) && (!va)) && vb) && (!vx)) && vy)) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

-- Round 7. Set the choice premise to ((x ↔ a) ∧ (y ↔ b)).

theorem r7_premises_witness : ∃ va vb vx vy vl vr vf : Bool,
    (((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl ==
      vr)) && vf) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r7_conclusion_excluded (va vb vx vy vl vr vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl ==
      vr)) && vf) && (!((vl && vr) && ((!vx) && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vf; decide +kernel)

theorem r7_original_excluded (va vb vx vy vl vr vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl ==
      vr)) && vf) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vf; decide +kernel)

theorem r7_probe1_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl ==
      vr)) && vf) && ((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r7_probe2_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && (vl ==
      vr)) && vf) && (((((!vs) && (!va)) && vb) && (!vx)) && vy)) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

-- Round 8. Set the care premise to (l ∨ r).

theorem r8_premises_witness : ∃ va vb vx vy vl vr vf : Bool,
    (((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && (vl || vr) && vf) = true := by
  exact ⟨false, false, false, false, true, false, true, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vx vy vl vr vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && (vl || vr) && vf) &&
      (!((vl && vr) && ((!vx) && (!vy))))) = true := by
  exact ⟨false, false, false, false, true, false, true, by decide⟩

theorem r8_original_excluded (va vb vx vy vl vr vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && (vl || vr) && vf) &&
      (!(vx == vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vf; decide +kernel)

theorem r8_probe1_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && (vl || vr) && vf) &&
      ((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r8_probe2_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && (vl || vr) && vf) &&
      (((((!vs) && (!va)) && vb) && (!vx)) && vy)) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

-- Round 9. Set the care premise to ((l ∨ r) ∧ (r → l)).

theorem r9_premises_witness : ∃ va vb vx vy vl vr vf : Bool,
    (((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf) = true := by
  exact ⟨false, false, false, false, true, false, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vx vy vl vr vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf) && (!((vl && vr) && ((!vx) && (!vy))))) = true := by
  exact ⟨false, false, false, false, true, false, true, by decide⟩

theorem r9_original_excluded (va vb vx vy vl vr vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vf; decide +kernel)

theorem r9_probe1_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf) && ((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r9_probe2_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf) && (((((!vs) && (!va)) && vb) && (!vx)) && vy)) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

-- Round 10. Set the parity premise to ((l ∧ ¬s) → r).

theorem r10_premises_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    (((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf && ((!(vl && (!vs))) || vr)) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf && ((!(vl && (!vs))) || vr)) && (!((vl && vr) && ((!vx) &&
      (!vy))))) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r10_original_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf && ((!(vl && (!vs))) || vr)) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

theorem r10_probe1_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf && ((!(vl && (!vs))) || vr)) && ((((vl && vr) && (!vs)) && (!vx))
      && (!vy))) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r10_probe2_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf && ((!(vl && (!vs))) || vr)) && (((((!vs) && (!va)) && vb) &&
      (!vx)) && vy)) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

-- Round 11. Test the goal ((l ∧ (¬s → r)) ∧ (¬x ∧ ¬y)).

theorem r11_premises_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    (((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf && ((!(vl && (!vs))) || vr)) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r11_conclusion_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf && ((!(vl && (!vs))) || vr)) && (!((vl && ((!(!vs)) || vr)) &&
      ((!vx) && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

theorem r11_original_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf && ((!(vl && (!vs))) || vr)) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

theorem r11_probe1_witness : ∃ va vb vx vy vl vr vs vf : Bool,
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf && ((!(vl && (!vs))) || vr)) && ((((vl && vr) && (!vs)) && (!vx))
      && (!vy))) = true := by
  exact ⟨false, false, false, false, true, true, false, true, by decide⟩

theorem r11_probe2_excluded (va vb vx vy vl vr vs vf : Bool) :
    ((((!va) && (vb == (!vf))) && ((vx == va) && (vy == vb)) && ((vl || vr) && ((!vr)
      || vl)) && vf && ((!(vl && (!vs))) || vr)) && (((((!vs) && (!va)) && vb) &&
      (!vx)) && vy)) = false := by
  first
  | grind
  | (revert va vb vx vy vl vr vs vf; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vx vy : Bool,
    ((vx == vy)) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vx vy vl vr vs : Bool,
    (((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem p2_possible : ∃ va vb vx vy vs : Bool,
    ((!(((((!vs) && (!va)) && vb) && (!vx)) && vy))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vx vy vl vr vs : Bool,
    ((vx == vy) && ((((vl && vr) && (!vs)) && (!vx)) && (!vy))) = true := by
  exact ⟨false, false, true, true, false, by decide⟩

theorem g_p2_possible : ∃ va vb vx vy vs : Bool,
    ((vx == vy) && (!(((((!vs) && (!va)) && vb) && (!vx)) && vy))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vx vy vl vr vs : Bool,
    ((!(((((!vs) && (!va)) && vb) && (!vx)) && vy)) && ((((vl && vr) && (!vs)) &&
      (!vx)) && (!vy))) = true := by
  exact ⟨false, false, false, false, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vx vy vl vr vs : Bool,
    ((vx == vy) && (!(((((!vs) && (!va)) && vb) && (!vx)) && vy)) && ((((vl && vr) &&
      (!vs)) && (!vx)) && (!vy))) = true := by
  exact ⟨false, false, false, false, true, true, false, by decide⟩

end Philosophy.Tests.Boolean.Fission
