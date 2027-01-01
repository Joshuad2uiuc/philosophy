module

import Init

/-!
# Turing · The imitation game

Can a waiting indicator defeat a common release time?

For each of the four role and text pairs, a machine and a human imitator face the same judge. In
the first batch early arrival matches the text bit exactly in role X. Release is always at tick
two. The judge compares text with the visible waiting indicator, treating a hidden indicator as
zero.

## Boolean variables

* `vr` — true role X
* `vb` — text bit
* `va` — machine batch early arrival
* `vc` — human batch early arrival
* `vm` — machine wait visible
* `vh` — human wait visible
* `vx` — judge says X in machine batch
* `vy` — judge says X in human batch
* `vn` — machine indicator reverses early and late

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* machine — `a ↔ (b ↔ r)`
* human — `c ↔ (b ↔ r)`
* display — `x ↔ (b ↔ (m ∧ ¬(a ↔ n)))`
* comparison — `y ↔ (b ↔ (h ∧ c))`
* channels — `m ∧ h`
* accuracy — `¬n`

Initial goal G — `(x ↔ r) ∧ (y ↔ r)`

* P1 (allow) — `(x ↔ y) ∧ (x ↔ r)`
* P2 (allow) — `(x ↔ y) ∧ ¬(x ↔ r)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ImitationGame

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va == vn)))))
      && (vy == (vb == (vh && vc))) && (vm && vh) && (!vn)) = true := by
  exact ⟨false, true, false, false, true, true, false, false, false, by decide⟩

theorem r0_conclusion_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && (!vn)) && (!((vx == vr)
      && (vy == vr)))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r0_probe1_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && (!vn)) && ((vx == vy) &&
      (vx == vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, false, false, by decide⟩

theorem r0_probe2_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && (!vn)) && ((vx == vy) &&
      (!(vx == vr)))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

-- Round 1. Test the goal x ↔ y.

theorem r1_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va == vn)))))
      && (vy == (vb == (vh && vc))) && (vm && vh) && (!vn)) = true := by
  exact ⟨false, true, false, false, true, true, false, false, false, by decide⟩

theorem r1_conclusion_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && (!vn)) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r1_original_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && (!vn)) && (!((vx == vr)
      && (vy == vr)))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r1_probe1_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && (!vn)) && ((vx == vy) &&
      (vx == vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, false, false, by decide⟩

theorem r1_probe2_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && (!vn)) && ((vx == vy) &&
      (!(vx == vr)))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

-- Round 2. Set the channels premise to ¬m ∧ h.

theorem r2_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va == vn)))))
      && (vy == (vb == (vh && vc))) && ((!vm) && vh) && (!vn)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && vh) && (!vn)) && (!(vx ==
      vy))) = true := by
  exact ⟨false, false, true, true, false, true, true, false, false, by decide⟩

theorem r2_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && vh) && (!vn)) && (!((vx ==
      vr) && (vy == vr)))) = true := by
  exact ⟨false, false, true, true, false, true, true, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && vh) && (!vn)) && ((vx == vy)
      && (vx == vr))) = true := by
  exact ⟨false, true, false, false, false, true, false, false, false, by decide⟩

theorem r2_probe2_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && vh) && (!vn)) && ((vx == vy)
      && (!(vx == vr)))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

-- Round 3. Set the channels premise to ¬m ∧ ¬h.

theorem r3_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va == vn)))))
      && (vy == (vb == (vh && vc))) && ((!vm) && (!vh)) && (!vn)) = true := by
  exact ⟨false, true, false, false, false, false, false, false, false, by decide⟩

theorem r3_conclusion_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && (!vh)) && (!vn)) && (!(vx ==
      vy))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r3_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && (!vh)) && (!vn)) && (!((vx ==
      vr) && (vy == vr)))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && (!vh)) && (!vn)) && ((vx ==
      vy) && (vx == vr))) = true := by
  exact ⟨false, true, false, false, false, false, false, false, false, by decide⟩

theorem r3_probe2_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && (!vh)) && (!vn)) && ((vx ==
      vy) && (!(vx == vr)))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, false, by decide⟩

-- Round 4. Test the goal x ↔ r.

theorem r4_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va == vn)))))
      && (vy == (vb == (vh && vc))) && ((!vm) && (!vh)) && (!vn)) = true := by
  exact ⟨false, true, false, false, false, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && (!vh)) && (!vn)) && (!(vx ==
      vr))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, false, by decide⟩

theorem r4_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && (!vh)) && (!vn)) && (!((vx ==
      vr) && (vy == vr)))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, false, by decide⟩

theorem r4_probe1_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && (!vh)) && (!vn)) && ((vx ==
      vy) && (vx == vr))) = true := by
  exact ⟨false, true, false, false, false, false, false, false, false, by decide⟩

theorem r4_probe2_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && ((!vm) && (!vh)) && (!vn)) && ((vx ==
      vy) && (!(vx == vr)))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, false, by decide⟩

-- Round 5. Set the channels premise to m ∧ ¬h.

theorem r5_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va == vn)))))
      && (vy == (vb == (vh && vc))) && (vm && (!vh)) && (!vn)) = true := by
  exact ⟨false, true, false, false, true, false, false, false, false, by decide⟩

theorem r5_conclusion_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh)) && (!vn)) && (!(vx ==
      vr))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r5_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh)) && (!vn)) && (!((vx ==
      vr) && (vy == vr)))) = true := by
  exact ⟨true, true, true, true, true, false, true, false, false, by decide⟩

theorem r5_probe1_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh)) && (!vn)) && ((vx == vy)
      && (vx == vr))) = true := by
  exact ⟨false, true, false, false, true, false, false, false, false, by decide⟩

theorem r5_probe2_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh)) && (!vn)) && ((vx == vy)
      && (!(vx == vr)))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

-- Round 6. Remove the accuracy premise.

theorem r6_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va == vn)))))
      && (vy == (vb == (vh && vc))) && (vm && (!vh))) = true := by
  exact ⟨false, true, false, false, true, false, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh))) && (!(vx == vr))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, true, by decide⟩

theorem r6_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh))) && (!((vx == vr) && (vy
      == vr)))) = true := by
  exact ⟨true, true, true, true, true, false, true, false, false, by decide⟩

theorem r6_probe1_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh))) && ((vx == vy) && (vx ==
      vr))) = true := by
  exact ⟨false, true, false, false, true, false, false, false, false, by decide⟩

theorem r6_probe2_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh))) && ((vx == vy) && (!(vx
      == vr)))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, true, by decide⟩

-- Round 7. Test the goal (x ↔ r) ↔ ¬n.

theorem r7_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va == vn)))))
      && (vy == (vb == (vh && vc))) && (vm && (!vh))) = true := by
  exact ⟨false, true, false, false, true, false, false, false, false, by decide⟩

theorem r7_conclusion_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh))) && (!((vx == vr) ==
      (!vn)))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r7_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh))) && (!((vx == vr) && (vy
      == vr)))) = true := by
  exact ⟨true, true, true, true, true, false, true, false, false, by decide⟩

theorem r7_probe1_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh))) && ((vx == vy) && (vx ==
      vr))) = true := by
  exact ⟨false, true, false, false, true, false, false, false, false, by decide⟩

theorem r7_probe2_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && (!vh))) && ((vx == vy) && (!(vx
      == vr)))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, true, by decide⟩

-- Round 8. Set the channels premise to m ∧ h.

theorem r8_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va == vn)))))
      && (vy == (vb == (vh && vc))) && (vm && vh)) = true := by
  exact ⟨false, true, false, false, true, true, false, false, false, by decide⟩

theorem r8_conclusion_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && (!((vx == vr) ==
      (!vn)))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r8_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && (!((vx == vr) && (vy ==
      vr)))) = true := by
  exact ⟨false, true, false, false, true, true, true, false, true, by decide⟩

theorem r8_probe1_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && ((vx == vy) && (vx ==
      vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, false, false, by decide⟩

theorem r8_probe2_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && ((vx == vy) && (!(vx ==
      vr)))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

-- Round 9. Test the goal x ↔ y.

theorem r9_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va == vn)))))
      && (vy == (vb == (vh && vc))) && (vm && vh)) = true := by
  exact ⟨false, true, false, false, true, true, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && (!(vx == vy))) = true := by
  exact ⟨false, true, false, false, true, true, true, false, true, by decide⟩

theorem r9_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && (!((vx == vr) && (vy ==
      vr)))) = true := by
  exact ⟨false, true, false, false, true, true, true, false, true, by decide⟩

theorem r9_probe1_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && ((vx == vy) && (vx ==
      vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, false, false, by decide⟩

theorem r9_probe2_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (vb == vr)) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && ((vx == vy) && (!(vx ==
      vr)))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

-- Round 10. Set the human premise to c ↔ ¬(b ↔ r).

theorem r10_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) = true := by
  exact ⟨true, true, true, false, true, true, true, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && (!(vx == vy))) = true := by
  exact ⟨true, true, true, false, true, true, true, false, false, by decide⟩

theorem r10_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && (!((vx == vr) && (vy ==
      vr)))) = true := by
  exact ⟨true, true, true, false, true, true, true, false, false, by decide⟩

theorem r10_probe1_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && ((vx == vy) && (vx ==
      vr))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r10_probe2_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh)) && ((vx == vy) && (!(vx ==
      vr)))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, true, by decide⟩

-- Round 11. Set the accuracy premise to n.

theorem r11_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && vn) = true := by
  exact ⟨true, true, true, false, true, true, false, false, true, by decide⟩

theorem r11_conclusion_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && vn) && (!(vx == vy))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r11_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && vn) && (!((vx == vr) &&
      (vy == vr)))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, true, by decide⟩

theorem r11_probe1_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && vn) && ((vx == vy) && (vx
      == vr))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r11_probe2_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && vn) && ((vx == vy) &&
      (!(vx == vr)))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, true, by decide⟩

-- Round 12. Test the goal ¬(x ↔ r) ∧ ¬(y ↔ r).

theorem r12_premises_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    ((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && vn) = true := by
  exact ⟨true, true, true, false, true, true, false, false, true, by decide⟩

theorem r12_conclusion_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && vn) && (!((!(vx == vr))
      && (!(vy == vr))))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r12_original_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && vn) && (!((vx == vr) &&
      (vy == vr)))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, true, by decide⟩

theorem r12_probe1_excluded (vr vb va vc vm vh vx vy vn : Bool) :
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && vn) && ((vx == vy) && (vx
      == vr))) = false := by
  first
  | grind
  | (revert vr vb va vc vm vh vx vy vn; decide +kernel)

theorem r12_probe2_witness : ∃ vr vb va vc vm vh vx vy vn : Bool,
    (((va == (vb == vr)) && (vc == (!(vb == vr))) && (vx == (vb == (vm && (!(va ==
      vn))))) && (vy == (vb == (vh && vc))) && (vm && vh) && vn) && ((vx == vy) &&
      (!(vx == vr)))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, true, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vr vx vy : Bool,
    (((vx == vr) && (vy == vr))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vr vx vy : Bool,
    (((vx == vy) && (vx == vr))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p2_for_p2_possible : ∃ vr vx vy : Bool,
    (((vx == vy) && (!(vx == vr)))) = true := by
  exact ⟨true, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vr vx vy : Bool,
    (((vx == vr) && (vy == vr)) && ((vx == vy) && (vx == vr))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p2_for_p2_impossible (vr vx vy : Bool) :
    (((vx == vr) && (vy == vr)) && ((vx == vy) && (!(vx == vr)))) = false := by
  first
  | grind
  | (revert vr vx vy; decide +kernel)

theorem p1_p2_for_p1_possible : ∃ vr vx vy : Bool,
    (((vx == vy) && (vx == vr))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p1_p2_for_p2_possible : ∃ vr vx vy : Bool,
    (((vx == vy) && (!(vx == vr)))) = true := by
  exact ⟨true, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vr vx vy : Bool,
    (((vx == vr) && (vy == vr)) && ((vx == vy) && (vx == vr))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_p2_for_p2_impossible (vr vx vy : Bool) :
    (((vx == vr) && (vy == vr)) && ((vx == vy) && (!(vx == vr)))) = false := by
  first
  | grind
  | (revert vr vx vy; decide +kernel)

end Philosophy.Tests.Boolean.ImitationGame
