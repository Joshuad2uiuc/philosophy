module

import Init

/-!
# Descartes · Cogito

Whose existence does an apparent recollection certify?

One present token representing a past thought when memory content is supplied. Attribution
concerns the same center at both dates. A recorded reason tracks citation only. No psychological
account of assent is assumed.

## Boolean variables

* `vm` — memory content presented
* `vl` — live conception now
* `vo` — current token assigned to center
* `vp` — center thought then
* `ve` — center exists now
* `vt` — center existed then
* `vr` — rule recognized beforehand
* `vu` — trace explicitly invokes that prior rule
* `vf` — memory source faithful

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* content — `m`
* present — `(l ∧ o) → e`
* past — `p → t`
* use — `u → r`
* accurate — `(m ∧ f) → p`

Initial goal G — `e`

* P1 (allow) — `((m ∧ (l ∧ o)) ∧ ((r ∧ ¬u) ∧ (e ∧ ¬t)))`
* P2 (forbid) — `((l ∧ o) ∧ ¬e)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Cogito

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp)) = true := by
  exact ⟨true, false, false, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp)) && (!ve)) = true := by
  exact ⟨true, false, false, false, false, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp)) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve && (!vt))))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, false, by decide⟩

theorem r0_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp)) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 1. Set the access premise to r.

theorem r1_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr) = true := by
  exact ⟨true, false, false, false, false, false, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr) && (!ve)) = true := by
  exact ⟨true, false, false, false, false, false, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve && (!vt))))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, false, by decide⟩

theorem r1_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 2. Set the record premise to u.

theorem r2_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu) = true := by
  exact ⟨true, false, false, false, false, false, true, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu) && (!ve)) = true := by
  exact ⟨true, false, false, false, false, false, true, true, false, by decide⟩

theorem r2_probe1_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve && (!vt))))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r2_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 3. Set the occasion premise to l.

theorem r3_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu && vl) = true := by
  exact ⟨true, true, false, false, false, false, true, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu && vl) && (!ve)) = true := by
  exact ⟨true, true, false, false, false, false, true, true, false, by decide⟩

theorem r3_probe1_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu && vl) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve &&
      (!vt))))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r3_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu && vl) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 4. Set the ownership premise to o.

theorem r4_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu && vl && vo) = true := by
  exact ⟨true, true, true, false, true, false, true, true, false, by decide⟩

theorem r4_conclusion_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu && vl && vo) && (!ve)) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r4_probe1_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu && vl && vo) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve
      && (!vt))))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r4_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && vu && vl && vo) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 5. Set the record premise to ¬u.

theorem r5_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && (!vu) && vl && vo) = true := by
  exact ⟨true, true, true, false, true, false, true, false, false, by decide⟩

theorem r5_conclusion_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && (!vu) && vl && vo) && (!ve)) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r5_probe1_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && (!vu) && vl && vo) && ((vm && (vl && vo)) && ((vr && (!vu)) &&
      (ve && (!vt))))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, false, by decide⟩

theorem r5_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vr && (!vu) && vl && vo) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 6. Remove the access premise.

theorem r6_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo) = true := by
  exact ⟨true, true, true, false, true, false, false, false, false, by decide⟩

theorem r6_conclusion_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo) && (!ve)) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r6_probe1_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve &&
      (!vt))))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, false, by decide⟩

theorem r6_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 7. Test the goal (e ∧ t).

theorem r7_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo) = true := by
  exact ⟨true, true, true, false, true, false, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo) && (!(ve && vt))) = true := by
  exact ⟨true, true, true, false, true, false, false, false, false, by decide⟩

theorem r7_original_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo) && (!ve)) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r7_probe1_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve &&
      (!vt))))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, false, by decide⟩

theorem r7_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 8. Set the fidelity premise to f.

theorem r8_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo && vf) = true := by
  exact ⟨true, true, true, true, true, true, false, false, true, by decide⟩

theorem r8_conclusion_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo && vf) && (!(ve && vt))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r8_original_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo && vf) && (!ve)) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r8_probe1_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo && vf) && ((vm && (vl && vo)) && ((vr && (!vu)) &&
      (ve && (!vt))))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r8_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((vm && ((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo && vf) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 9. Remove the content premise.

theorem r9_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf)) || vp)
      && (!vu) && vl && vo && vf) = true := by
  exact ⟨false, true, true, false, true, false, false, false, true, by decide⟩

theorem r9_conclusion_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf)) || vp)
      && (!vu) && vl && vo && vf) && (!(ve && vt))) = true := by
  exact ⟨false, true, true, false, true, false, false, false, true, by decide⟩

theorem r9_original_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf)) || vp)
      && (!vu) && vl && vo && vf) && (!ve)) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r9_probe1_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf)) || vp)
      && (!vu) && vl && vo && vf) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve &&
      (!vt))))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r9_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf)) || vp)
      && (!vu) && vl && vo && vf) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 10. Test the goal e.

theorem r10_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf)) || vp)
      && (!vu) && vl && vo && vf) = true := by
  exact ⟨false, true, true, false, true, false, false, false, true, by decide⟩

theorem r10_conclusion_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf)) || vp)
      && (!vu) && vl && vo && vf) && (!ve)) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r10_probe1_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf)) || vp)
      && (!vu) && vl && vo && vf) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve &&
      (!vt))))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r10_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((((!(vl && vo)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf)) || vp)
      && (!vu) && vl && vo && vf) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Round 11. Set the present premise to ((l ∧ o) ∧ u) → e.

theorem r11_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (((!((vl && vo) && vu)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && (!vu) && vl && vo && vf) = true := by
  exact ⟨false, true, true, false, false, false, false, false, true, by decide⟩

theorem r11_conclusion_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((((!((vl && vo) && vu)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm &&
      vf)) || vp) && (!vu) && vl && vo && vf) && (!ve)) = true := by
  exact ⟨false, true, true, false, false, false, false, false, true, by decide⟩

theorem r11_probe1_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((((!((vl && vo) && vu)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm &&
      vf)) || vp) && (!vu) && vl && vo && vf) && ((vm && (vl && vo)) && ((vr && (!vu))
      && (ve && (!vt))))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r11_probe2_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    ((((!((vl && vo) && vu)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm &&
      vf)) || vp) && (!vu) && vl && vo && vf) && ((vl && vo) && (!ve))) = true := by
  exact ⟨false, true, true, false, false, false, false, false, true, by decide⟩

-- Round 12. Set the record premise to u.

theorem r12_premises_witness : ∃ vm vl vo vp ve vt vr vu vf : Bool,
    (((!((vl && vo) && vu)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm && vf))
      || vp) && vu && vl && vo && vf) = true := by
  exact ⟨false, true, true, false, true, false, true, true, true, by decide⟩

theorem r12_conclusion_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((((!((vl && vo) && vu)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm &&
      vf)) || vp) && vu && vl && vo && vf) && (!ve)) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r12_probe1_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((((!((vl && vo) && vu)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm &&
      vf)) || vp) && vu && vl && vo && vf) && ((vm && (vl && vo)) && ((vr && (!vu)) &&
      (ve && (!vt))))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

theorem r12_probe2_excluded (vm vl vo vp ve vt vr vu vf : Bool) :
    ((((!((vl && vo) && vu)) || ve) && ((!vp) || vt) && ((!vu) || vr) && ((!(vm &&
      vf)) || vp) && vu && vl && vo && vf) && ((vl && vo) && (!ve))) = false := by
  first
  | grind
  | (revert vm vl vo vp ve vt vr vu vf; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ ve : Bool,
    (ve) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vm vl vo ve vt vr vu : Bool,
    (((vm && (vl && vo)) && ((vr && (!vu)) && (ve && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem p2_possible : ∃ vl vo ve : Bool,
    ((!((vl && vo) && (!ve)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vm vl vo ve vt vr vu : Bool,
    (ve && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve && (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem g_p2_possible : ∃ vl vo ve : Bool,
    (ve && (!((vl && vo) && (!ve)))) = true := by
  exact ⟨false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vm vl vo ve vt vr vu : Bool,
    ((!((vl && vo) && (!ve))) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve &&
      (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vm vl vo ve vt vr vu : Bool,
    (ve && (!((vl && vo) && (!ve))) && ((vm && (vl && vo)) && ((vr && (!vu)) && (ve &&
      (!vt))))) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

end Philosophy.Tests.Boolean.Cogito
