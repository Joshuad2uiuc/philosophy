module

import Init

/-!
# Anselm and Gaunilo · The greatest conceivable being

Does one highest nature imply a single bearer?

Two descriptions pick eligible candidates at tied top rank unless the scope of comparison
changes. A third unreal inferior is stipulated to improve to the first. The shared-source rule
tests a separate argument in Monologion IV.

## Boolean variables

* `va` — first is actual
* `vb` — second is actual
* `vx` — first has a superior conceivable eligible rival
* `vy` — second has a superior conceivable eligible rival
* `vi` — the descriptions pick one bearer
* `vn` — the candidates share one nature
* `vd` — a non-ranking relation distinguishes them
* `vs` — their excellence depends on an eligible external source

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* rank — `(¬x ∧ ¬y)`
* premium — `((¬a → x) ∧ (¬b → y))`
* identity — `(i → ((a ↔ b) ∧ ((x ↔ y) ∧ (n ∧ ¬d))))`

Initial goal G — `(a ∧ b)`

* P1 (allow) — `a ∧ b ∧ ¬x ∧ ¬y ∧ d ∧ ¬i ∧ n`
* P2 (forbid) — `s ∧ ¬x ∧ ¬y`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Conceivability

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vx vy vi vn vd : Bool,
    (((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd)))))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem r0_conclusion_excluded (va vb vx vy vi vn vd : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd)))))) && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd; decide +kernel)

theorem r0_probe1_witness : ∃ va vb vx vy vi vn vd : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd)))))) && ((((((va && vb) && (!vx)) && (!vy))
      && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem r0_probe2_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd)))))) && ((vs && (!vx)) && (!vy))) = true := by
  exact ⟨true, true, false, false, false, false, false, true, by decide⟩

-- Round 1. Test the goal ((a ∧ b) ∧ i).

theorem r1_premises_witness : ∃ va vb vx vy vi vn vd : Bool,
    (((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd)))))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vx vy vi vn vd : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd)))))) && (!((va && vb) && vi))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem r1_original_excluded (va vb vx vy vi vn vd : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd)))))) && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd; decide +kernel)

theorem r1_probe1_witness : ∃ va vb vx vy vi vn vd : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd)))))) && ((((((va && vb) && (!vx)) && (!vy))
      && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem r1_probe2_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd)))))) && ((vs && (!vx)) && (!vy))) = true := by
  exact ⟨true, true, false, false, false, false, false, true, by decide⟩

-- Round 2. Set the difference premise to ¬d.

theorem r2_premises_witness : ∃ va vb vx vy vi vn vd : Bool,
    (((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd)) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vx vy vi vn vd : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd)) && (!((va && vb) && vi))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem r2_original_excluded (va vb vx vy vi vn vd : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd)) && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd; decide +kernel)

theorem r2_probe1_excluded (va vb vx vy vi vn vd : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd)) && ((((((va && vb) && (!vx)) &&
      (!vy)) && vd) && (!vi)) && vn)) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd; decide +kernel)

theorem r2_probe2_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd)) && ((vs && (!vx)) && (!vy))) = true := by
  exact ⟨true, true, false, false, false, false, false, true, by decide⟩

-- Round 3. Set the source premise to (s ∨ n).

theorem r3_premises_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    (((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn)) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn)) && (!((va && vb)
      && vi))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r3_original_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn)) && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r3_probe1_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn)) && ((((((va &&
      vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r3_probe2_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn)) && ((vs && (!vx))
      && (!vy))) = true := by
  exact ⟨true, true, false, false, false, false, false, true, by decide⟩

-- Round 4. Set the priority premise to (s → (x ∧ y)).

theorem r4_premises_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    (((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn) && ((!vs) || (vx
      && vy))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn) && ((!vs) || (vx
      && vy))) && (!((va && vb) && vi))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r4_original_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn) && ((!vs) || (vx
      && vy))) && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r4_probe1_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn) && ((!vs) || (vx
      && vy))) && ((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r4_probe2_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn) && ((!vs) || (vx
      && vy))) && ((vs && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

-- Round 5. Test the goal ((a ∧ b) ∧ n).

theorem r5_premises_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    (((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn) && ((!vs) || (vx
      && vy))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r5_conclusion_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn) && ((!vs) || (vx
      && vy))) && (!((va && vb) && vn))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r5_original_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn) && ((!vs) || (vx
      && vy))) && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r5_probe1_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn) && ((!vs) || (vx
      && vy))) && ((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r5_probe2_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (!vd) && (vs || vn) && ((!vs) || (vx
      && vy))) && ((vs && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

-- Round 6. Set the difference premise to d.

theorem r6_premises_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    (((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r6_conclusion_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && (!((va && vb) && vn))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r6_original_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r6_probe1_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && ((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r6_probe2_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && ((vs && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

-- Round 7. Set the rank premise to (¬x ∨ ¬y).

theorem r7_premises_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    (((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && (!((va && vb) && vn))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, by decide⟩

theorem r7_original_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && (!(va && vb))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, by decide⟩

theorem r7_probe1_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && ((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r7_probe2_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && ((vs && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

-- Round 8. Test the goal ((a ∨ b) ∧ n).

theorem r8_premises_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    (((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r8_conclusion_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && (!((va || vb) && vn))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r8_original_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && (!(va && vb))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, by decide⟩

theorem r8_probe1_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && ((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r8_probe2_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx &&
      vy))) && ((vs && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

-- Round 9. Set the priority premise to (s → (x ∨ y)).

theorem r9_premises_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    (((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx ||
      vy))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx ||
      vy))) && (!((va || vb) && vn))) = true := by
  exact ⟨false, true, true, false, false, false, true, true, by decide⟩

theorem r9_original_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx ||
      vy))) && (!(va && vb))) = true := by
  exact ⟨false, true, true, false, false, true, true, false, by decide⟩

theorem r9_probe1_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx ||
      vy))) && ((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r9_probe2_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) || (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx ||
      vy))) && ((vs && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

-- Round 10. Set the rank premise to (¬x ∧ ¬y).

theorem r10_premises_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    (((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx ||
      vy))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r10_conclusion_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx ||
      vy))) && (!((va || vb) && vn))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r10_original_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx ||
      vy))) && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r10_probe1_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx ||
      vy))) && ((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r10_probe2_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && vd && (vs || vn) && ((!vs) || (vx ||
      vy))) && ((vs && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

-- Round 11. Remove the difference premise.

theorem r11_premises_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    (((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (vs || vn) && ((!vs) || (vx || vy))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r11_conclusion_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (vs || vn) && ((!vs) || (vx || vy)))
      && (!((va || vb) && vn))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r11_original_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (vs || vn) && ((!vs) || (vx || vy)))
      && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r11_probe1_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (vs || vn) && ((!vs) || (vx || vy)))
      && ((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r11_probe2_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (vs || vn) && ((!vs) || (vx || vy)))
      && ((vs && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

-- Round 12. Test the goal (((a ∧ b) ∧ n) ∧ (d → ¬i)).

theorem r12_premises_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    (((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (vs || vn) && ((!vs) || (vx || vy))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r12_conclusion_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (vs || vn) && ((!vs) || (vx || vy)))
      && (!(((va && vb) && vn) && ((!vd) || (!vi))))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r12_original_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (vs || vn) && ((!vs) || (vx || vy)))
      && (!(va && vb))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

theorem r12_probe1_witness : ∃ va vb vx vy vi vn vd vs : Bool,
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (vs || vn) && ((!vs) || (vx || vy)))
      && ((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r12_probe2_excluded (va vb vx vy vi vn vd vs : Bool) :
    ((((!vx) && (!vy)) && (((!(!va)) || vx) && ((!(!vb)) || vy)) && ((!vi) || ((va ==
      vb) && ((vx == vy) && (vn && (!vd))))) && (vs || vn) && ((!vs) || (vx || vy)))
      && ((vs && (!vx)) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vi vn vd vs; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb : Bool,
    ((va && vb)) = true := by
  exact ⟨true, true, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vx vy vi vn vd : Bool,
    (((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem p2_possible : ∃ vx vy vs : Bool,
    ((!((vs && (!vx)) && (!vy)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vx vy vi vn vd : Bool,
    ((va && vb) && ((((((va && vb) && (!vx)) && (!vy)) && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, by decide⟩

theorem g_p2_possible : ∃ va vb vx vy vs : Bool,
    ((va && vb) && (!((vs && (!vx)) && (!vy)))) = true := by
  exact ⟨true, true, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vx vy vi vn vd vs : Bool,
    ((!((vs && (!vx)) && (!vy))) && ((((((va && vb) && (!vx)) && (!vy)) && vd) &&
      (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vx vy vi vn vd vs : Bool,
    ((va && vb) && (!((vs && (!vx)) && (!vy))) && ((((((va && vb) && (!vx)) && (!vy))
      && vd) && (!vi)) && vn)) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

end Philosophy.Tests.Boolean.Conceivability
