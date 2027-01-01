module

import Init

/-!
# Marx · Surplus value

Can a final sale premium absorb the spinner's three shillings?

Journals remain (21,3,24) and (24,3,30) with no stock. Each wage buys six hours at half a
shilling per hour. Intermediate value exceeds 24 by q in {0,2,3}. The final sale exceeds value
by e in {0,1,3}. Signed excess can be negative.

## Boolean variables

* `vt` — q equals three
* `vm` — q equals two
* `vh` — e equals three
* `vl` — e equals one
* `vu` — supplier works over six productive hours
* `vd` — spinner works over six productive hours
* `vg` — combined productive hours exceed twelve
* `vb` — an audit certifies a strict upper bound below three on q

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* internal — `¬(t ∧ m)`
* external — `¬(h ∧ l)`
* supply — `u ↔ (t ∨ m)`
* spin — `d ↔ (¬t ∧ (¬h ∧ ¬(m ∧ l)))`
* total — `g ↔ ¬h`
* prices — `¬h ∧ ¬l`
* audit — `b → ¬t`

Initial goal G — `d`

* P1 (allow) — `(t ∧ ¬h) ∧ (¬l ∧ (¬d ∧ g))`
* P2 (forbid) — `(h ∧ ¬t) ∧ (¬m ∧ (u ∨ d))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.SurplusValue

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r0_conclusion_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt))) &&
      (!vd)) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r0_probe1_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt))) &&
      ((vt && (!vh)) && ((!vl) && ((!vd) && vg)))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r0_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt))) &&
      ((vh && (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 1. Test the goal g ∧ (u ∨ d).

theorem r1_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r1_conclusion_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt))) &&
      (!(vg && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r1_original_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt))) &&
      (!vd)) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r1_probe1_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt))) &&
      ((vt && (!vh)) && ((!vl) && ((!vd) && vg)))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r1_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt))) &&
      ((vh && (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 2. Set the bound premise to b.

theorem r2_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt)) &&
      vb) = true := by
  exact ⟨false, false, false, false, false, true, true, true, by decide⟩

theorem r2_conclusion_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt)) &&
      vb) && (!(vg && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r2_original_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt)) &&
      vb) && (!vd)) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r2_probe1_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt)) &&
      vb) && ((vt && (!vh)) && ((!vl) && ((!vd) && vg)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r2_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt)) &&
      vb) && ((vh && (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 3. Test the goal d.

theorem r3_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt)) &&
      vb) = true := by
  exact ⟨false, false, false, false, false, true, true, true, by decide⟩

theorem r3_conclusion_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt)) &&
      vb) && (!vd)) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r3_probe1_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt)) &&
      vb) && ((vt && (!vh)) && ((!vl) && ((!vd) && vg)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r3_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vh) && (!vl)) && ((!vb) || (!vt)) &&
      vb) && ((vh && (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 4. Set the prices premise to ¬h.

theorem r4_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb) = true := by
  exact ⟨false, true, false, true, true, false, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb) &&
      (!vd)) = true := by
  exact ⟨false, true, false, true, true, false, true, true, by decide⟩

theorem r4_probe1_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb) && ((vt
      && (!vh)) && ((!vl) && ((!vd) && vg)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r4_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb) && ((vh
      && (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 5. Test the goal g → d.

theorem r5_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb) = true := by
  exact ⟨false, true, false, true, true, false, true, true, by decide⟩

theorem r5_conclusion_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb) &&
      (!((!vg) || vd))) = true := by
  exact ⟨false, true, false, true, true, false, true, true, by decide⟩

theorem r5_original_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb) &&
      (!vd)) = true := by
  exact ⟨false, true, false, true, true, false, true, true, by decide⟩

theorem r5_probe1_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb) && ((vt
      && (!vh)) && ((!vl) && ((!vd) && vg)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r5_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb) && ((vh
      && (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 6. Set the tighter premise to ¬m.

theorem r6_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb &&
      (!vm)) = true := by
  exact ⟨false, false, false, false, false, true, true, true, by decide⟩

theorem r6_conclusion_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb &&
      (!vm)) && (!((!vg) || vd))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r6_original_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb &&
      (!vm)) && (!vd)) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r6_probe1_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb &&
      (!vm)) && ((vt && (!vh)) && ((!vl) && ((!vd) && vg)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r6_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && (!vh) && ((!vb) || (!vt)) && vb &&
      (!vm)) && ((vh && (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 7. Remove the prices premise.

theorem r7_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && vb && (!vm)) = true := by
  exact ⟨false, false, true, false, false, false, false, true, by decide⟩

theorem r7_conclusion_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && vb && (!vm)) &&
      (!((!vg) || vd))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r7_original_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && vb && (!vm)) &&
      (!vd)) = true := by
  exact ⟨false, false, true, false, false, false, false, true, by decide⟩

theorem r7_probe1_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && vb && (!vm)) && ((vt
      && (!vh)) && ((!vl) && ((!vd) && vg)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r7_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && vb && (!vm)) && ((vh
      && (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 8. Test the goal g ∧ (u ∨ d).

theorem r8_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && vb && (!vm)) = true := by
  exact ⟨false, false, true, false, false, false, false, true, by decide⟩

theorem r8_conclusion_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && vb && (!vm)) &&
      (!(vg && (vu || vd)))) = true := by
  exact ⟨false, false, true, false, false, false, false, true, by decide⟩

theorem r8_original_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && vb && (!vm)) &&
      (!vd)) = true := by
  exact ⟨false, false, true, false, false, false, false, true, by decide⟩

theorem r8_probe1_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && vb && (!vm)) && ((vt
      && (!vh)) && ((!vl) && ((!vd) && vg)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r8_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && vb && (!vm)) && ((vh
      && (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 9. Remove the bound premise.

theorem r9_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vm)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vm)) && (!(vg &&
      (vu || vd)))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r9_original_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vm)) && (!vd)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vm)) && ((vt &&
      (!vh)) && ((!vl) && ((!vd) && vg)))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r9_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vm)) && ((vh &&
      (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 10. Test the goal (u ∨ d) → g.

theorem r10_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vm)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vm)) && (!((!(vu
      || vd)) || vg))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

theorem r10_original_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vm)) && (!vd)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vm)) && ((vt &&
      (!vh)) && ((!vl) && ((!vd) && vg)))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r10_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vm)) && ((vh &&
      (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 11. Remove the tighter premise.

theorem r11_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt))) && (!((!(vu || vd)) ||
      vg))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

theorem r11_original_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt))) && (!vd)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r11_probe1_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt))) && ((vt && (!vh)) &&
      ((!vl) && ((!vd) && vg)))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r11_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt))) && ((vh && (!vt)) &&
      ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 12. Test the goal g → (u ∨ d).

theorem r12_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r12_conclusion_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt))) && (!((!vg) || (vu ||
      vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r12_original_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt))) && (!vd)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r12_probe1_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt))) && ((vt && (!vh)) &&
      ((!vl) && ((!vd) && vg)))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r12_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt))) && ((vh && (!vt)) &&
      ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 13. Set the prices premise to ¬h.

theorem r13_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vh)) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r13_conclusion_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vh)) && (!((!vg)
      || (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r13_original_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vh)) && (!vd)) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r13_probe1_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vh)) && ((vt &&
      (!vh)) && ((!vl) && ((!vd) && vg)))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r13_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vh)) && ((vh &&
      (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Round 14. Test the goal g ∧ (u ∨ d).

theorem r14_premises_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    ((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vh)) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r14_conclusion_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vh)) && (!(vg &&
      (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

theorem r14_original_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vh)) && (!vd)) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r14_probe1_witness : ∃ vt vm vh vl vu vd vg vb : Bool,
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vh)) && ((vt &&
      (!vh)) && ((!vl) && ((!vd) && vg)))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r14_probe2_excluded (vt vm vh vl vu vd vg vb : Bool) :
    (((!(vt && vm)) && (!(vh && vl)) && (vu == (vt || vm)) && (vd == ((!vt) && ((!vh)
      && (!(vm && vl))))) && (vg == (!vh)) && ((!vb) || (!vt)) && (!vh)) && ((vh &&
      (!vt)) && ((!vm) && (vu || vd)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg vb; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vd : Bool,
    (vd) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vt vh vl vd vg : Bool,
    (((vt && (!vh)) && ((!vl) && ((!vd) && vg)))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem p2_possible : ∃ vt vm vh vu vd : Bool,
    ((!((vh && (!vt)) && ((!vm) && (vu || vd))))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vt vh vl vd vg : Bool) :
    (vd && ((vt && (!vh)) && ((!vl) && ((!vd) && vg)))) = false := by
  first
  | grind
  | (revert vt vh vl vd vg; decide +kernel)

theorem g_p2_possible : ∃ vt vm vh vu vd : Bool,
    (vd && (!((vh && (!vt)) && ((!vm) && (vu || vd))))) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vt vm vh vl vu vd vg : Bool,
    ((!((vh && (!vt)) && ((!vm) && (vu || vd)))) && ((vt && (!vh)) && ((!vl) && ((!vd)
      && vg)))) = true := by
  exact ⟨true, false, false, false, false, false, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vt vm vh vl vu vd vg : Bool) :
    (vd && (!((vh && (!vt)) && ((!vm) && (vu || vd)))) && ((vt && (!vh)) && ((!vl) &&
      ((!vd) && vg)))) = false := by
  first
  | grind
  | (revert vt vm vh vl vu vd vg; decide +kernel)

end Philosophy.Tests.Boolean.SurplusValue
