module

import Init

/-!
# Hume · Miracles and testimony

Can five independent voices lose their force through recruitment?

Five positive reports come from two or five independent sources. Prior odds are 1 to 9999. The
positive rates given occurrence and nonoccurrence are 9/10 and 1/10. Retaining all positives and
half the negatives changes these rates to 18/19 and 2/11 among retained sources. The protocol
likelihood ratio is separately observed. The Boolean test takes the threshold comparisons as
premises.

## Boolean variables

* `vn` — five distinct roots instead of two
* `vr` — retain every positive and half the negatives instead of all
* `vf` — protocol nine times likelier under occurrence
* `vg` — protocol nine times likelier under nonoccurrence
* `vh` — reports alone clear ratio 9999
* `vl` — reports alone clear ratio 1111
* `vt` — reports alone clear ratio 89991
* `vw` — overall posterior exceeds one half

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* ancestry — `n`
* sampling — `¬r`
* design — `(¬f ∧ ¬g)`
* options — `¬(f ∧ g)`
* thresholds — `((h ↔ (n ∧ ¬r)) ∧ ((l ↔ n) ∧ ¬t))`
* update — `(w ↔ h)`

Initial goal G — `w`

* P1 (allow) — `n ∧ r ∧ ¬f ∧ ¬g ∧ ¬h ∧ l ∧ ¬w`
* P2 (forbid) — `n ∧ ¬r ∧ ¬f ∧ ¬g ∧ ¬w`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Miracles

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (vn && (!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) &&
      ((vl == vn) && (!vt))) && (vw == vh)) = true := by
  exact ⟨true, false, false, false, true, true, false, true, by decide⟩

theorem r0_conclusion_excluded (vn vr vf vg vh vl vt vw : Bool) :
    ((vn && (!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) &&
      ((vl == vn) && (!vt))) && (vw == vh)) && (!vw)) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

theorem r0_probe1_excluded (vn vr vf vg vh vl vt vw : Bool) :
    ((vn && (!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) &&
      ((vl == vn) && (!vt))) && (vw == vh)) && ((((((vn && vr) && (!vf)) && (!vg)) &&
      (!vh)) && vl) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

theorem r0_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    ((vn && (!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) &&
      ((vl == vn) && (!vt))) && (vw == vh)) && ((((vn && (!vr)) && (!vf)) && (!vg)) &&
      (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 1. Remove the ancestry premise.

theorem r1_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl ==
      vn) && (!vt))) && (vw == vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl ==
      vn) && (!vt))) && (vw == vh)) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r1_probe1_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl ==
      vn) && (!vt))) && (vw == vh)) && ((((((vn && vr) && (!vf)) && (!vg)) && (!vh))
      && vl) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

theorem r1_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl ==
      vn) && (!vt))) && (vw == vh)) && ((((vn && (!vr)) && (!vf)) && (!vg)) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 2. Test the goal (w ↔ n).

theorem r2_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl ==
      vn) && (!vt))) && (vw == vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r2_conclusion_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl ==
      vn) && (!vt))) && (vw == vh)) && (!(vw == vn))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

theorem r2_original_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl ==
      vn) && (!vt))) && (vw == vh)) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r2_probe1_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl ==
      vn) && (!vt))) && (vw == vh)) && ((((((vn && vr) && (!vf)) && (!vg)) && (!vh))
      && vl) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

theorem r2_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!vr) && ((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl ==
      vn) && (!vt))) && (vw == vh)) && ((((vn && (!vr)) && (!vf)) && (!vg)) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 3. Remove the sampling premise.

theorem r3_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) &&
      (!vt))) && (vw == vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) &&
      (!vt))) && (vw == vh)) && (!(vw == vn))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r3_original_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) &&
      (!vt))) && (vw == vh)) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) &&
      (!vt))) && (vw == vh)) && ((((((vn && vr) && (!vf)) && (!vg)) && (!vh)) && vl)
      && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r3_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    ((((!vf) && (!vg)) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) &&
      (!vt))) && (vw == vh)) && ((((vn && (!vr)) && (!vf)) && (!vg)) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 4. Set the design premise to ¬g.

theorem r4_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw
      == vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == vh)) && (!(vw == vn))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r4_original_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == vh)) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r4_probe1_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == vh)) && ((((((vn && vr) && (!vf)) && (!vg)) && (!vh)) && vl) && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r4_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == vh)) && ((((vn && (!vr)) && (!vf)) && (!vg)) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 5. Set the update premise to (w ↔ ((f ∧ l) ∨ (¬f ∧ h))).

theorem r5_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw
      == ((vf && vl) || ((!vf) && vh)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == ((vf && vl) || ((!vf) && vh)))) && (!(vw == vn))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r5_original_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == ((vf && vl) || ((!vf) && vh)))) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r5_probe1_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == ((vf && vl) || ((!vf) && vh)))) && ((((((vn && vr) && (!vf)) && (!vg)) &&
      (!vh)) && vl) && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r5_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == ((vf && vl) || ((!vf) && vh)))) && ((((vn && (!vr)) && (!vf)) && (!vg))
      && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 6. Test the goal ((n ∧ f) → w).

theorem r6_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw
      == ((vf && vl) || ((!vf) && vh)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r6_conclusion_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == ((vf && vl) || ((!vf) && vh)))) && (!((!(vn && vf)) || vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

theorem r6_original_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == ((vf && vl) || ((!vf) && vh)))) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r6_probe1_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == ((vf && vl) || ((!vf) && vh)))) && ((((((vn && vr) && (!vf)) && (!vg)) &&
      (!vh)) && vl) && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r6_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!vg) && (!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) &&
      (vw == ((vf && vl) || ((!vf) && vh)))) && ((((vn && (!vr)) && (!vf)) && (!vg))
      && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 7. Remove the design premise.

theorem r7_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((!vf) && vh)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r7_conclusion_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((!vf) && vh)))) && (!((!(vn && vf)) || vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

theorem r7_original_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((!vf) && vh)))) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r7_probe1_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((!vf) && vh)))) && ((((((vn && vr) && (!vf)) && (!vg)) && (!vh)) &&
      vl) && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r7_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((!vf) && vh)))) && ((((vn && (!vr)) && (!vf)) && (!vg)) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 8. Test the goal (g → ¬w).

theorem r8_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((!vf) && vh)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((!vf) && vh)))) && (!((!vg) || (!vw)))) = true := by
  exact ⟨true, false, false, true, true, true, false, true, by decide⟩

theorem r8_original_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((!vf) && vh)))) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r8_probe1_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((!vf) && vh)))) && ((((((vn && vr) && (!vf)) && (!vg)) && (!vh)) &&
      vl) && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r8_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((!vf) && vh)))) && ((((vn && (!vr)) && (!vf)) && (!vg)) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 9. Set the update premise to (w ↔ ((f ∧ l) ∨ ((g ∧ t) ∨ ((¬f ∧ ¬g) ∧ h)))).

theorem r9_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && (!((!vg) || (!vw)))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

theorem r9_original_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && ((((((vn && vr) &&
      (!vf)) && (!vg)) && (!vh)) && vl) && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r9_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && ((((vn && (!vr)) &&
      (!vf)) && (!vg)) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 10. Test the goal ((¬r ∧ n) → w).

theorem r10_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && (!((!((!vr) && vn)) ||
      vw))) = true := by
  exact ⟨true, false, false, true, true, true, false, false, by decide⟩

theorem r10_original_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && ((((((vn && vr) &&
      (!vf)) && (!vg)) && (!vh)) && vl) && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r10_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && ((((vn && (!vr)) &&
      (!vf)) && (!vg)) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Round 11. Test the goal (w ↔ (n ∧ (¬g ∧ (¬r ∨ f)))).

theorem r11_premises_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    ((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r11_conclusion_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && (!(vw == (vn && ((!vg)
      && ((!vr) || vf)))))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

theorem r11_original_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && (!vw)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r11_probe1_witness : ∃ vn vr vf vg vh vl vt vw : Bool,
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && ((((((vn && vr) &&
      (!vf)) && (!vg)) && (!vh)) && vl) && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r11_probe2_excluded (vn vr vf vg vh vl vt vw : Bool) :
    (((!(vf && vg)) && ((vh == (vn && (!vr))) && ((vl == vn) && (!vt))) && (vw == ((vf
      && vl) || ((vg && vt) || (((!vf) && (!vg)) && vh))))) && ((((vn && (!vr)) &&
      (!vf)) && (!vg)) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vt vw; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vw : Bool,
    (vw) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vn vr vf vg vh vl vw : Bool,
    (((((((vn && vr) && (!vf)) && (!vg)) && (!vh)) && vl) && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem p2_possible : ∃ vn vr vf vg vw : Bool,
    ((!((((vn && (!vr)) && (!vf)) && (!vg)) && (!vw)))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vn vr vf vg vh vl vw : Bool) :
    (vw && ((((((vn && vr) && (!vf)) && (!vg)) && (!vh)) && vl) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vw; decide +kernel)

theorem g_p2_possible : ∃ vn vr vf vg vw : Bool,
    (vw && (!((((vn && (!vr)) && (!vf)) && (!vg)) && (!vw)))) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vn vr vf vg vh vl vw : Bool,
    ((!((((vn && (!vr)) && (!vf)) && (!vg)) && (!vw))) && ((((((vn && vr) && (!vf)) &&
      (!vg)) && (!vh)) && vl) && (!vw))) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vn vr vf vg vh vl vw : Bool) :
    (vw && (!((((vn && (!vr)) && (!vf)) && (!vg)) && (!vw))) && ((((((vn && vr) &&
      (!vf)) && (!vg)) && (!vh)) && vl) && (!vw))) = false := by
  first
  | grind
  | (revert vn vr vf vg vh vl vw; decide +kernel)

end Philosophy.Tests.Boolean.Miracles
