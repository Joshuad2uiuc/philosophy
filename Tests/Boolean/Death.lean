module

import Init

/-!
# Epicurus · Why death is nothing to us

Can possible deprivation persist despite an adverse future?

One person has up to three continuations with fixed positive, negative and zero added value. A
row selects one nonempty evidence-compatible narrowing. Universal success over those selections
means each retains a possible gain. No time of felt harm is posited.

## Boolean variables

* `vg` — gain available
* `vb` — adverse tail available
* `vn` — neutral tail available
* `vu` — gain and adverse initially inseparable
* `vv` — gain and neutral initially inseparable
* `vw` — adverse and neutral initially inseparable
* `vx` — gain retained
* `vy` — adverse retained
* `vz` — neutral retained

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* available — `((x → g) ∧ ((y → b) ∧ (z → n)))`
* witness — `(x ∨ (y ∨ z))`
* original — `(g ∧ (b ∧ ¬n))`
* filter — `((u → (x ↔ y)) ∧ ((v → (x ↔ z)) ∧ (w → (y ↔ z))))`
* domain — `((u → (g ∧ b)) ∧ ((v → (g ∧ n)) ∧ (w → (b ∧ n))))`
* partition — `(((u ∧ v) → w) ∧ (((u ∧ w) → v) ∧ ((v ∧ w) → u)))`

Initial goal G — `x`

* P1 (allow) — `g ∧ b ∧ ¬n ∧ u ∧ x ∧ y`
* P2 (forbid) — `g ∧ b ∧ u ∧ y ∧ ¬x`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Death

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu)))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu)))) && (!vx)) = true := by
  exact ⟨true, true, false, false, false, false, false, true, false, by decide⟩

theorem r0_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu)))) && (((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r0_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu)))) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 1. Set the evidence premise to u.

theorem r1_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu))) && vu) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r1_conclusion_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu))) && vu) && (!vx)) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

theorem r1_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu))) && vu) && (((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r1_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu))) && vu) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 2. Test the goal (x ∧ ¬y).

theorem r2_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu))) && vu) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu))) && vu) && (!(vx && (!vy)))) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r2_original_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu))) && vu) && (!vx)) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

theorem r2_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu))) && vu) && (((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r2_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && (vg
      && (vb && (!vn))) && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw)
      || (vy == vz)))) && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw)
      || (vb && vn)))) && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv
      && vw)) || vu))) && vu) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 3. Set the original premise to g.

theorem r3_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && vu) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && vu) && (!(vx && (!vy)))) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r3_original_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && vu) && (!vx)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, true, by decide⟩

theorem r3_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && vu) && (((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r3_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && vu) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 4. Test the goal x.

theorem r4_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && vu) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r4_conclusion_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && vu) && (!vx)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, true, by decide⟩

theorem r4_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && vu) && (((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r4_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && vu) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 5. Set the evidence premise to (u ∧ ¬w).

theorem r5_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (vu && (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (vu && (!vw))) && (!vx)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, true, by decide⟩

theorem r5_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (vu && (!vw))) && (((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r5_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (vu && (!vw))) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 6. Set the evidence premise to (u ∧ (n → w)).

theorem r6_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (vu && ((!vn) || vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r6_conclusion_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (vu && ((!vn) || vw))) && (!vx)) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

theorem r6_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (vu && ((!vn) || vw))) && (((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r6_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (vu && ((!vn) || vw))) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 7. Set the evidence premise to (b → (u ∧ (n → w))).

theorem r7_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && ((!vb) || (vu && ((!vn) || vw)))) = true := by
  exact ⟨true, false, false, false, false, false, true, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && ((!vb) || (vu && ((!vn) || vw)))) && (!vx)) = true := by
  exact ⟨true, false, true, false, false, false, false, false, true, by decide⟩

theorem r7_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && ((!vb) || (vu && ((!vn) || vw)))) && (((((vg && vb) && (!vn)) && vu) && vx)
      && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r7_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && ((!vb) || (vu && ((!vn) || vw)))) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 8. Set the evidence premise to ((b → u) ∧ (n → v)).

theorem r8_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (((!vb) || vu) && ((!vn) || vv))) = true := by
  exact ⟨true, false, false, false, false, false, true, false, false, by decide⟩

theorem r8_conclusion_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (((!vb) || vu) && ((!vn) || vv))) && (!vx)) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

theorem r8_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (((!vb) || vu) && ((!vn) || vv))) && (((((vg && vb) && (!vn)) && vu) && vx)
      && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r8_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && (((!vv) || (vx == vz)) && ((!vw) || (vy == vz))))
      && (((!vu) || (vg && vb)) && (((!vv) || (vg && vn)) && ((!vw) || (vb && vn))))
      && (((!(vu && vv)) || vw) && (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))
      && (((!vb) || vu) && ((!vn) || vv))) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 9. Set the filter premise to ((u → (x ↔ y)) ∧ (w → (y ↔ z))).

theorem r9_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu))) && (((!vb) || vu) && ((!vn) ||
      vv))) = true := by
  exact ⟨true, false, false, false, false, false, true, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu))) && (((!vb) || vu) && ((!vn) ||
      vv))) && (!vx)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, true, by decide⟩

theorem r9_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu))) && (((!vb) || vu) && ((!vn) ||
      vv))) && (((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r9_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu))) && (((!vb) || vu) && ((!vn) ||
      vv))) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 10. Test the goal (b → x).

theorem r10_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu))) && (((!vb) || vu) && ((!vn) ||
      vv))) = true := by
  exact ⟨true, false, false, false, false, false, true, false, false, by decide⟩

theorem r10_conclusion_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu))) && (((!vb) || vu) && ((!vn) ||
      vv))) && (!((!vb) || vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

theorem r10_original_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu))) && (((!vb) || vu) && ((!vn) ||
      vv))) && (!vx)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, true, by decide⟩

theorem r10_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu))) && (((!vb) || vu) && ((!vn) ||
      vv))) && (((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r10_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu))) && (((!vb) || vu) && ((!vn) ||
      vv))) && ((((vg && vb) && vu) && vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 11. Remove the evidence premise.

theorem r11_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))) = true := by
  exact ⟨true, false, false, false, false, false, true, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))) && (!((!vb) || vx))) = true := by
  exact ⟨true, true, false, false, false, false, false, true, false, by decide⟩

theorem r11_original_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))) && (!vx)) = true := by
  exact ⟨true, true, false, false, false, false, false, true, false, by decide⟩

theorem r11_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))) && (((((vg && vb) && (!vn))
      && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r11_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))) && ((((vg && vb) && vu) &&
      vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Round 12. Test the goal (((b → u) ∧ (n → (w ∧ u))) → x).

theorem r12_premises_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    ((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))) = true := by
  exact ⟨true, false, false, false, false, false, true, false, false, by decide⟩

theorem r12_conclusion_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))) && (!((!(((!vb) || vu) &&
      ((!vn) || (vw && vu)))) || vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

theorem r12_original_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))) && (!vx)) = true := by
  exact ⟨true, true, false, false, false, false, false, true, false, by decide⟩

theorem r12_probe1_witness : ∃ vg vb vn vu vv vw vx vy vz : Bool,
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))) && (((((vg && vb) && (!vn))
      && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, false, false, true, true, false, by decide⟩

theorem r12_probe2_excluded (vg vb vn vu vv vw vx vy vz : Bool) :
    (((((!vx) || vg) && (((!vy) || vb) && ((!vz) || vn))) && (vx || (vy || vz)) && vg
      && (((!vu) || (vx == vy)) && ((!vw) || (vy == vz))) && (((!vu) || (vg && vb)) &&
      (((!vv) || (vg && vn)) && ((!vw) || (vb && vn)))) && (((!(vu && vv)) || vw) &&
      (((!(vu && vw)) || vv) && ((!(vv && vw)) || vu)))) && ((((vg && vb) && vu) &&
      vy) && (!vx))) = false := by
  first
  | grind
  | (revert vg vb vn vu vv vw vx vy vz; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vx : Bool,
    (vx) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vg vb vn vu vx vy : Bool,
    ((((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, true, true, by decide⟩

theorem p2_possible : ∃ vg vb vu vx vy : Bool,
    ((!((((vg && vb) && vu) && vy) && (!vx)))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vg vb vn vu vx vy : Bool,
    (vx && (((((vg && vb) && (!vn)) && vu) && vx) && vy)) = true := by
  exact ⟨true, true, false, true, true, true, by decide⟩

theorem g_p2_possible : ∃ vg vb vu vx vy : Bool,
    (vx && (!((((vg && vb) && vu) && vy) && (!vx)))) = true := by
  exact ⟨false, false, false, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vg vb vn vu vx vy : Bool,
    ((!((((vg && vb) && vu) && vy) && (!vx))) && (((((vg && vb) && (!vn)) && vu) &&
      vx) && vy)) = true := by
  exact ⟨true, true, false, true, true, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vg vb vn vu vx vy : Bool,
    (vx && (!((((vg && vb) && vu) && vy) && (!vx))) && (((((vg && vb) && (!vn)) && vu)
      && vx) && vy)) = true := by
  exact ⟨true, true, false, true, true, true, by decide⟩

end Philosophy.Tests.Boolean.Death
