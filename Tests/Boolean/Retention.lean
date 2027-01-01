module

import Init

/-!
# Husserl · Retention and the melody

Can an opening note replace a missing age mark?

Both phrases start at 3 and end at 1. Each has one or two interior pitches drawn from 0 and 2.
They have the same length. An absent earlier interior note is encoded as zero.

## Boolean variables

* `vh` — both phrases have two interior notes
* `vx` — first penultimate pitch is 2
* `vy` — second penultimate pitch is 2
* `va` — first earlier interior pitch is 2
* `vb` — second earlier interior pitch is 2
* `vm` — full unordered past pitch bags match
* `vf` — the penultimate occurrence fades from both reports
* `vv` — the surviving unordered reports match

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* encoding — `¬h → (¬a ∧ ¬b)`
* bag — `m ↔ (((a ∧ x) ↔ (b ∧ y)) ∧ ((a ∨ x) ↔ (b ∨ y)))`
* visible — `v ↔ ((¬f ∧ m) ∨ (f ∧ (a ↔ b)))`
* length — `¬h`
* retain — `¬f`

Initial goal G — `x ↔ y`

* P1 (allow) — `(h ∧ m) ∧ (¬f ∧ ¬(x ↔ y))`
* P2 (forbid) — `(¬h ∧ m) ∧ ¬(x ↔ y)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Retention

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && (!vf)) = true := by
  exact ⟨false, true, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && (!vf)) && (!(vx == vy))) = true := by
  exact ⟨false, true, false, false, false, false, false, false, by decide⟩

theorem r0_probe1_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && (!vf)) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r0_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && (!vf)) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 1. Set the report premise to v.

theorem r1_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && (!vf) && vv) = true := by
  exact ⟨false, false, false, false, false, true, false, true, by decide⟩

theorem r1_conclusion_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && (!vf) && vv) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r1_probe1_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && (!vf) && vv) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r1_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && (!vf) && vv) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 2. Remove the retain premise.

theorem r2_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && vv) = true := by
  exact ⟨false, false, false, false, false, true, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && vv) && (!(vx == vy))) = true := by
  exact ⟨false, true, false, false, false, false, true, true, by decide⟩

theorem r2_probe1_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && vv) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r2_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && vv) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 3. Test the goal m → (x ↔ y).

theorem r3_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && vv) = true := by
  exact ⟨false, false, false, false, false, true, false, true, by decide⟩

theorem r3_conclusion_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && vv) && (!((!vm) || (vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r3_original_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && vv) && (!(vx == vy))) = true := by
  exact ⟨false, true, false, false, false, false, true, true, by decide⟩

theorem r3_probe1_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && vv) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r3_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && (!vh)
      && vv) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 4. Set the length premise to h.

theorem r4_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv) && (!((!vm) || (vx == vy)))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r4_original_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv) && (!(vx == vy))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r4_probe1_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r4_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 5. Set the first premise to ¬a.

theorem r5_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va)) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va)) && (!((!vm) || (vx == vy)))) = true := by
  exact ⟨true, true, false, false, true, true, false, true, by decide⟩

theorem r5_original_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va)) && (!(vx == vy))) = true := by
  exact ⟨true, true, false, false, true, true, false, true, by decide⟩

theorem r5_probe1_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va)) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = true := by
  exact ⟨true, true, false, false, true, true, false, true, by decide⟩

theorem r5_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va)) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 6. Set the alignment premise to a ↔ b.

theorem r6_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb)) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r6_conclusion_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb)) && (!((!vm) || (vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r6_original_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb)) && (!(vx == vy))) = true := by
  exact ⟨true, true, false, false, false, false, true, true, by decide⟩

theorem r6_probe1_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb)) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r6_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb)) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 7. Test the goal v → (x ↔ y).

theorem r7_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb)) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r7_conclusion_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb)) && (!((!vv) || (vx == vy)))) = true := by
  exact ⟨true, true, false, false, false, false, true, true, by decide⟩

theorem r7_original_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb)) && (!(vx == vy))) = true := by
  exact ⟨true, true, false, false, false, false, true, true, by decide⟩

theorem r7_probe1_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb)) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r7_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb)) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 8. Set the retain premise to ¬f.

theorem r8_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb) && (!vf)) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r8_conclusion_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb) && (!vf)) && (!((!vv) || (vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r8_original_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb) && (!vf)) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r8_probe1_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb) && (!vf)) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r8_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!va) && (va == vb) && (!vf)) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 9. Remove the first premise.

theorem r9_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (va == vb) && (!vf)) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r9_conclusion_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (va == vb) && (!vf)) && (!((!vv) || (vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r9_original_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (va == vb) && (!vf)) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r9_probe1_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (va == vb) && (!vf)) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r9_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (va == vb) && (!vf)) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 10. Remove the alignment premise.

theorem r10_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!vf)) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!vf)) && (!((!vv) || (vx == vy)))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r10_original_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!vf)) && (!(vx == vy))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r10_probe1_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!vf)) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r10_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vh &&
      vv && (!vf)) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 11. Remove the length premise.

theorem r11_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv &&
      (!vf)) = true := by
  exact ⟨false, false, false, false, false, true, false, true, by decide⟩

theorem r11_conclusion_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv &&
      (!vf)) && (!((!vv) || (vx == vy)))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r11_original_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv &&
      (!vf)) && (!(vx == vy))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r11_probe1_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv &&
      (!vf)) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r11_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv &&
      (!vf)) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 12. Test the goal (x ↔ y) ↔ (a ↔ b).

theorem r12_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv &&
      (!vf)) = true := by
  exact ⟨false, false, false, false, false, true, false, true, by decide⟩

theorem r12_conclusion_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv &&
      (!vf)) && (!((vx == vy) == (va == vb)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

theorem r12_original_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv &&
      (!vf)) && (!(vx == vy))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r12_probe1_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv &&
      (!vf)) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r12_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv &&
      (!vf)) && (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Round 13. Remove the retain premise.

theorem r13_premises_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    (((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv) = true := by
  exact ⟨false, false, false, false, false, true, false, true, by decide⟩

theorem r13_conclusion_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv) &&
      (!((vx == vy) == (va == vb)))) = true := by
  exact ⟨false, true, false, false, false, false, true, true, by decide⟩

theorem r13_original_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv) &&
      (!(vx == vy))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r13_probe1_witness : ∃ vh vx vy va vb vm vf vv : Bool,
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv) &&
      ((vh && vm) && ((!vf) && (!(vx == vy))))) = true := by
  exact ⟨true, false, true, true, false, true, false, true, by decide⟩

theorem r13_probe2_excluded (vh vx vy va vb vm vf vv : Bool) :
    ((((!(!vh)) || ((!va) && (!vb))) && (vm == (((va && vx) == (vb && vy)) && ((va ||
      vx) == (vb || vy)))) && (vv == (((!vf) && vm) || (vf && (va == vb)))) && vv) &&
      (((!vh) && vm) && (!(vx == vy)))) = false := by
  first
  | grind
  | (revert vh vx vy va vb vm vf vv; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vx vy : Bool,
    ((vx == vy)) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vh vx vy vm vf : Bool,
    (((vh && vm) && ((!vf) && (!(vx == vy))))) = true := by
  exact ⟨true, true, false, true, false, by decide⟩

theorem p2_possible : ∃ vh vx vy vm : Bool,
    ((!(((!vh) && vm) && (!(vx == vy))))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vh vx vy vm vf : Bool) :
    ((vx == vy) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = false := by
  first
  | grind
  | (revert vh vx vy vm vf; decide +kernel)

theorem g_p2_possible : ∃ vh vx vy vm : Bool,
    ((vx == vy) && (!(((!vh) && vm) && (!(vx == vy))))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vh vx vy vm vf : Bool,
    ((!(((!vh) && vm) && (!(vx == vy)))) && ((vh && vm) && ((!vf) && (!(vx == vy))))) = true := by
  exact ⟨true, true, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vh vx vy vm vf : Bool) :
    ((vx == vy) && (!(((!vh) && vm) && (!(vx == vy)))) && ((vh && vm) && ((!vf) &&
      (!(vx == vy))))) = false := by
  first
  | grind
  | (revert vh vx vy vm vf; decide +kernel)

end Philosophy.Tests.Boolean.Retention
