module

import Init

/-!
# Putnam · Twin Earth

Does one community determine a travelling novice's extension?

One community has two labs. The novice defers to a single lab at each visit. True denotes H₂O
and false XYZ. Both kinds occur in the shared test scene. Local samples and lab standards may
vary independently.

## Boolean variables

* `va` — first lab selects H₂O
* `vb` — second lab selects H₂O
* `vf` — first visit follows first lab
* `vg` — second visit follows first lab
* `vx` — first local stock H₂O
* `vy` — second local stock H₂O
* `vu` — first extension includes H₂O
* `vv` — second extension includes H₂O

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* authority — `(a ↔ b)`
* locality — `(x ↔ y)`
* deference — `((u ↔ ((f ∧ a) ∨ (¬f ∧ b))) ∧ (v ↔ ((g ∧ a) ∨ (¬g ∧ b))))`

Initial goal G — `(u ↔ v)`

* P1 (allow) — `((x ↔ y) ∧ (¬(a ↔ b) ∧ ¬(u ↔ v)))`
* P2 (allow) — `(¬(x ↔ y) ∧ ((f ↔ g) ∧ (u ↔ v)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.TwinEarth

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((va == vb) && (vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg
      && va) || ((!vg) && vb))))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((va == vb) && (vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv ==
      ((vg && va) || ((!vg) && vb))))) && (!(vu == vv))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r0_probe1_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((va == vb) && (vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv ==
      ((vg && va) || ((!vg) && vb))))) && ((vx == vy) && ((!(va == vb)) && (!(vu ==
      vv))))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r0_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((va == vb) && (vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv ==
      ((vg && va) || ((!vg) && vb))))) && ((!(vx == vy)) && ((vf == vg) && (vu ==
      vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Round 1. Remove the authority premise.

theorem r1_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb))))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb))))) && (!(vu == vv))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb))))) && ((vx == vy) && ((!(va == vb)) && (!(vu == vv))))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r1_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb))))) && ((!(vx == vy)) && ((vf == vg) && (vu == vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Round 2. Set the first premise to (x ↔ a).

theorem r2_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va)) && (!(vu == vv))) = true := by
  exact ⟨false, true, false, true, false, false, true, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va)) && ((vx == vy) && ((!(va == vb)) && (!(vu ==
      vv))))) = true := by
  exact ⟨false, true, false, true, false, false, true, false, by decide⟩

theorem r2_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va)) && ((!(vx == vy)) && ((vf == vg) && (vu ==
      vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Round 3. Set the authority premise to ¬(a ↔ b).

theorem r3_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb))) = true := by
  exact ⟨false, true, true, true, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb))) && (!(vu == vv))) = true := by
  exact ⟨false, true, false, true, false, false, true, false, by decide⟩

theorem r3_probe1_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb))) && ((vx == vy) && ((!(va ==
      vb)) && (!(vu == vv))))) = true := by
  exact ⟨false, true, false, true, false, false, true, false, by decide⟩

theorem r3_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb))) && ((!(vx == vy)) && ((vf ==
      vg) && (vu == vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Round 4. Set the allegiance premise to (f ↔ g).

theorem r4_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) = true := by
  exact ⟨false, true, true, true, false, false, false, false, by decide⟩

theorem r4_conclusion_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) && (!(vu == vv))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r4_probe1_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) && ((vx == vy) &&
      ((!(va == vb)) && (!(vu == vv))))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r4_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) && ((!(vx == vy))
      && ((vf == vg) && (vu == vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Round 5. Set the locality premise to ¬(x ↔ y).

theorem r5_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r5_conclusion_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) && (!(vu == vv))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r5_probe1_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) && ((vx == vy) &&
      ((!(va == vb)) && (!(vu == vv))))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r5_probe2_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) && ((!(vx == vy))
      && ((vf == vg) && (vu == vv)))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

-- Round 6. Test the goal ((u ↔ x) ∧ (v ↔ y)).

theorem r6_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) && (!((vu == vx)
      && (vv == vy)))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r6_original_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) && (!(vu == vv))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r6_probe1_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) && ((vx == vy) &&
      ((!(va == vb)) && (!(vu == vv))))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r6_probe2_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (vf == vg)) && ((!(vx == vy))
      && ((vf == vg) && (vu == vv)))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

-- Round 7. Set the allegiance premise to ¬(f ↔ g).

theorem r7_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg))) && (!((vu ==
      vx) && (vv == vy)))) = true := by
  exact ⟨false, true, false, true, false, true, true, false, by decide⟩

theorem r7_original_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg))) && (!(vu ==
      vv))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r7_probe1_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg))) && ((vx == vy)
      && ((!(va == vb)) && (!(vu == vv))))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r7_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg))) && ((!(vx ==
      vy)) && ((vf == vg) && (vu == vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Round 8. Set the start premise to f.

theorem r8_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r8_conclusion_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) &&
      (!((vu == vx) && (vv == vy)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r8_original_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) && (!(vu
      == vv))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r8_probe1_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) && ((vx
      == vy) && ((!(va == vb)) && (!(vu == vv))))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r8_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((!(vx == vy)) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) &&
      ((!(vx == vy)) && ((vf == vg) && (vu == vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Round 9. Set the locality premise to (x ↔ y).

theorem r9_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) &&
      (!((vu == vx) && (vv == vy)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r9_original_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) && (!(vu
      == vv))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r9_probe1_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) && ((vx
      == vy) && ((!(va == vb)) && (!(vu == vv))))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r9_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) &&
      ((!(vx == vy)) && ((vf == vg) && (vu == vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Round 10. Test the goal ¬(u ↔ v).

theorem r10_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r10_conclusion_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) &&
      (!(!(vu == vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r10_original_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) && (!(vu
      == vv))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r10_probe1_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) && ((vx
      == vy) && ((!(va == vb)) && (!(vu == vv))))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r10_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(va == vb)) && (!(vf == vg)) && vf) &&
      ((!(vx == vy)) && ((vf == vg) && (vu == vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Round 11. Remove the authority premise.

theorem r11_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(vf == vg)) && vf) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(vf == vg)) && vf) && (!(!(vu == vv)))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r11_original_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(vf == vg)) && vf) && (!(vu == vv))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r11_probe1_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(vf == vg)) && vf) && ((vx == vy) && ((!(va
      == vb)) && (!(vu == vv))))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r11_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(vf == vg)) && vf) && ((!(vx == vy)) && ((vf
      == vg) && (vu == vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Round 12. Test the goal ((u ↔ v) ↔ (a ↔ b)).

theorem r12_premises_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    ((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(vf == vg)) && vf) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r12_conclusion_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(vf == vg)) && vf) && (!((vu == vv) == (va
      == vb)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

theorem r12_original_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(vf == vg)) && vf) && (!(vu == vv))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r12_probe1_witness : ∃ va vb vf vg vx vy vu vv : Bool,
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(vf == vg)) && vf) && ((vx == vy) && ((!(va
      == vb)) && (!(vu == vv))))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r12_probe2_excluded (va vb vf vg vx vy vu vv : Bool) :
    (((vx == vy) && ((vu == ((vf && va) || ((!vf) && vb))) && (vv == ((vg && va) ||
      ((!vg) && vb)))) && (vx == va) && (!(vf == vg)) && vf) && ((!(vx == vy)) && ((vf
      == vg) && (vu == vv)))) = false := by
  first
  | grind
  | (revert va vb vf vg vx vy vu vv; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vu vv : Bool,
    ((vu == vv)) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vx vy vu vv : Bool,
    (((vx == vy) && ((!(va == vb)) && (!(vu == vv))))) = true := by
  exact ⟨true, false, false, false, true, false, by decide⟩

theorem p2_for_p2_possible : ∃ vf vg vx vy vu vv : Bool,
    (((!(vx == vy)) && ((vf == vg) && (vu == vv)))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vx vy vu vv : Bool) :
    ((vu == vv) && ((vx == vy) && ((!(va == vb)) && (!(vu == vv))))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv; decide +kernel)

theorem g_p2_for_p2_possible : ∃ vf vg vx vy vu vv : Bool,
    ((vu == vv) && ((!(vx == vy)) && ((vf == vg) && (vu == vv)))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vx vy vu vv : Bool,
    (((vx == vy) && ((!(va == vb)) && (!(vu == vv))))) = true := by
  exact ⟨true, false, false, false, true, false, by decide⟩

theorem p1_p2_for_p2_possible : ∃ vf vg vx vy vu vv : Bool,
    (((!(vx == vy)) && ((vf == vg) && (vu == vv)))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vx vy vu vv : Bool) :
    ((vu == vv) && ((vx == vy) && ((!(va == vb)) && (!(vu == vv))))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv; decide +kernel)

theorem g_p1_p2_for_p2_possible : ∃ vf vg vx vy vu vv : Bool,
    ((vu == vv) && ((!(vx == vy)) && ((vf == vg) && (vu == vv)))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

end Philosophy.Tests.Boolean.TwinEarth
