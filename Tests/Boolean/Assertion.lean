module

import Init

/-!
# Heidegger · Assertion and practical interpretation

Does a framing repair license following a trim report at the same limit?

A novice faces the same acceptable hammer weight and limit in framing and finishing. The two
correct reports are supplied. Action means successful application on this one decision. Mastery
is left open.

## Boolean variables

* `vf` — independent framing repair
* `vt` — independent trim repair
* `vr` — accurate framing report
* `vs` — accurate trim report
* `va` — successful framing action
* `vb` — successful trim action
* `vd` — direct trim skill
* `vc` — verified shared technique
* `vn` — shared nail size

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* exercise — `(f ∧ (r ∧ s))`
* framing — `(a ↔ (f ∧ r))`
* trim — `(b ↔ (d ∨ (s ∧ (f ∨ t))))`

Initial goal G — `(a ∧ b)`

* P1 (allow) — `(n ∧ (a ∧ (s ∧ ¬b)))`
* P2 (forbid) — `(d ∧ ¬b)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Assertion

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vf vt vr vs va vb vd : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vf || vt))))) = true := by
  exact ⟨true, false, true, true, true, true, false, by decide⟩

theorem r0_conclusion_excluded (vf vt vr vs va vb vd : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vf || vt)))))
      && (!(va && vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd; decide +kernel)

theorem r0_probe1_excluded (vf vt vr vs va vb vd vn : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vf || vt)))))
      && (vn && (va && (vs && (!vb))))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vn; decide +kernel)

theorem r0_probe2_excluded (vf vt vr vs va vb vd : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vf || vt)))))
      && (vd && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd; decide +kernel)

-- Round 1. Set the trim premise to (b ↔ (d ∨ (s ∧ t))).

theorem r1_premises_witness : ∃ vf vt vr vs va vb vd : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt)))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vf vt vr vs va vb vd : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt)))) && (!(va
      && vb))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vf vt vr vs va vb vd vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt)))) && (vn
      && (va && (vs && (!vb))))) = true := by
  exact ⟨true, false, true, true, true, false, false, true, by decide⟩

theorem r1_probe2_excluded (vf vt vr vs va vb vd : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt)))) && (vd
      && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd; decide +kernel)

-- Round 2. Test the goal (a ∧ ¬b).

theorem r2_premises_witness : ∃ vf vt vr vs va vb vd : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt)))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vf vt vr vs va vb vd : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt)))) && (!(va
      && (!vb)))) = true := by
  exact ⟨true, true, true, true, true, true, false, by decide⟩

theorem r2_original_witness : ∃ vf vt vr vs va vb vd : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt)))) && (!(va
      && vb))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vf vt vr vs va vb vd vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt)))) && (vn
      && (va && (vs && (!vb))))) = true := by
  exact ⟨true, false, true, true, true, false, false, true, by decide⟩

theorem r2_probe2_excluded (vf vt vr vs va vb vd : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt)))) && (vd
      && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd; decide +kernel)

-- Round 3. Set the record premise to ¬t.

theorem r3_premises_witness : ∃ vf vt vr vs va vb vd : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vf vt vr vs va vb vd : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt))
      && (!(va && (!vb)))) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r3_original_witness : ∃ vf vt vr vs va vb vd : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt))
      && (!(va && vb))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r3_probe1_witness : ∃ vf vt vr vs va vb vd vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt))
      && (vn && (va && (vs && (!vb))))) = true := by
  exact ⟨true, false, true, true, true, false, false, true, by decide⟩

theorem r3_probe2_excluded (vf vt vr vs va vb vd : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt))
      && (vd && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd; decide +kernel)

-- Round 4. Set the baseline premise to ¬d.

theorem r4_premises_witness : ∃ vf vt vr vs va vb vd : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)
      && (!vd)) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r4_conclusion_excluded (vf vt vr vs va vb vd : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)
      && (!vd)) && (!(va && (!vb)))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd; decide +kernel)

theorem r4_original_witness : ∃ vf vt vr vs va vb vd : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)
      && (!vd)) && (!(va && vb))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r4_probe1_witness : ∃ vf vt vr vs va vb vd vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)
      && (!vd)) && (vn && (va && (vs && (!vb))))) = true := by
  exact ⟨true, false, true, true, true, false, false, true, by decide⟩

theorem r4_probe2_excluded (vf vt vr vs va vb vd : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)
      && (!vd)) && (vd && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd; decide +kernel)

-- Round 5. Test the goal (s ∧ ¬b).

theorem r5_premises_witness : ∃ vf vt vr vs va vb vd : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)
      && (!vd)) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r5_conclusion_excluded (vf vt vr vs va vb vd : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)
      && (!vd)) && (!(vs && (!vb)))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd; decide +kernel)

theorem r5_original_witness : ∃ vf vt vr vs va vb vd : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)
      && (!vd)) && (!(va && vb))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem r5_probe1_witness : ∃ vf vt vr vs va vb vd vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)
      && (!vd)) && (vn && (va && (vs && (!vb))))) = true := by
  exact ⟨true, false, true, true, true, false, false, true, by decide⟩

theorem r5_probe2_excluded (vf vt vr vs va vb vd : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && vt))) && (!vt)
      && (!vd)) && (vd && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd; decide +kernel)

-- Round 6. Set the trim premise to (b ↔ (d ∨ (s ∧ (t ∨ (c ∧ f))))).

theorem r6_premises_witness : ∃ vf vt vr vs va vb vd vc : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd)) = true := by
  exact ⟨true, false, true, true, true, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vf vt vr vs va vb vd vc : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd)) && (!(vs && (!vb)))) = true := by
  exact ⟨true, false, true, true, true, true, false, true, by decide⟩

theorem r6_original_witness : ∃ vf vt vr vs va vb vd vc : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd)) && (!(va && vb))) = true := by
  exact ⟨true, false, true, true, true, false, false, false, by decide⟩

theorem r6_probe1_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd)) && (vn && (va && (vs && (!vb))))) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, by decide⟩

theorem r6_probe2_excluded (vf vt vr vs va vb vd vc : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd)) && (vd && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc; decide +kernel)

-- Round 7. Set the comparison premise to n.

theorem r7_premises_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, by decide⟩

theorem r7_conclusion_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn) && (!(vs && (!vb)))) = true := by
  exact ⟨true, false, true, true, true, true, false, true, true, by decide⟩

theorem r7_original_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn) && (!(va && vb))) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, by decide⟩

theorem r7_probe1_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn) && (vn && (va && (vs && (!vb))))) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, by decide⟩

theorem r7_probe2_excluded (vf vt vr vs va vb vd vc vn : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn) && (vd && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc vn; decide +kernel)

-- Round 8. Set the generalize premise to (n → c).

theorem r8_premises_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn && ((!vn) || vc)) = true := by
  exact ⟨true, false, true, true, true, true, false, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn && ((!vn) || vc)) && (!(vs && (!vb)))) = true := by
  exact ⟨true, false, true, true, true, true, false, true, true, by decide⟩

theorem r8_original_excluded (vf vt vr vs va vb vd vc vn : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn && ((!vn) || vc)) && (!(va && vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc vn; decide +kernel)

theorem r8_probe1_excluded (vf vt vr vs va vb vd vc vn : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn && ((!vn) || vc)) && (vn && (va && (vs &&
      (!vb))))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc vn; decide +kernel)

theorem r8_probe2_excluded (vf vt vr vs va vb vd vc vn : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn && ((!vn) || vc)) && (vd && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc vn; decide +kernel)

-- Round 9. Test the goal (a ∧ b).

theorem r9_premises_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn && ((!vn) || vc)) = true := by
  exact ⟨true, false, true, true, true, true, false, true, true, by decide⟩

theorem r9_conclusion_excluded (vf vt vr vs va vb vd vc vn : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn && ((!vn) || vc)) && (!(va && vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc vn; decide +kernel)

theorem r9_probe1_excluded (vf vt vr vs va vb vd vc vn : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn && ((!vn) || vc)) && (vn && (va && (vs &&
      (!vb))))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc vn; decide +kernel)

theorem r9_probe2_excluded (vf vt vr vs va vb vd vc vn : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn && ((!vn) || vc)) && (vd && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc vn; decide +kernel)

-- Round 10. Remove the generalize premise.

theorem r10_premises_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn) && (!(va && vb))) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, by decide⟩

theorem r10_probe1_witness : ∃ vf vt vr vs va vb vd vc vn : Bool,
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn) && (vn && (va && (vs && (!vb))))) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, by decide⟩

theorem r10_probe2_excluded (vf vt vr vs va vb vd vc vn : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vn) && (vd && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc vn; decide +kernel)

-- Round 11. Set the comparison premise to c.

theorem r11_premises_witness : ∃ vf vt vr vs va vb vd vc : Bool,
    ((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vc) = true := by
  exact ⟨true, false, true, true, true, true, false, true, by decide⟩

theorem r11_conclusion_excluded (vf vt vr vs va vb vd vc : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vc) && (!(va && vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc; decide +kernel)

theorem r11_probe1_excluded (vf vt vr vs va vb vd vc vn : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vc) && (vn && (va && (vs && (!vb))))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc vn; decide +kernel)

theorem r11_probe2_excluded (vf vt vr vs va vb vd vc : Bool) :
    (((vf && (vr && vs)) && (va == (vf && vr)) && (vb == (vd || (vs && (vt || (vc &&
      vf))))) && (!vt) && (!vd) && vc) && (vd && (!vb))) = false := by
  first
  | grind
  | (revert vf vt vr vs va vb vd vc; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb : Bool,
    ((va && vb)) = true := by
  exact ⟨true, true, by decide⟩

theorem p1_for_p1_possible : ∃ vs va vb vn : Bool,
    ((vn && (va && (vs && (!vb))))) = true := by
  exact ⟨true, true, false, true, by decide⟩

theorem p2_possible : ∃ vb vd : Bool,
    ((!(vd && (!vb)))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_impossible (vs va vb vn : Bool) :
    ((va && vb) && (vn && (va && (vs && (!vb))))) = false := by
  first
  | grind
  | (revert vs va vb vn; decide +kernel)

theorem g_p2_possible : ∃ va vb vd : Bool,
    ((va && vb) && (!(vd && (!vb)))) = true := by
  exact ⟨true, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vs va vb vd vn : Bool,
    ((!(vd && (!vb))) && (vn && (va && (vs && (!vb))))) = true := by
  exact ⟨true, true, false, false, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vs va vb vd vn : Bool) :
    ((va && vb) && (!(vd && (!vb))) && (vn && (va && (vs && (!vb))))) = false := by
  first
  | grind
  | (revert vs va vb vd vn; decide +kernel)

end Philosophy.Tests.Boolean.Assertion
