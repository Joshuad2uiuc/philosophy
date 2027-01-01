module

import Init

/-!
# Mill · The case for free speech

What did the bystander gain from a live objection?

A bystander answers the original question correctly. Test one further application of the same
doctrine and a separate context-sensitive protection rule.

## Boolean variables

* `vn` — challenge goes beyond the rehearsal script
* `vs` — script supplies the needed distinction
* `vl` — a live critic is present
* `vr` — critic supplies a relevant reply
* `vu` — bystander takes up the distinction
* `vj` — bystander can justify the new application
* `ve` — an excited crowd is outside the dealer's house
* `vh` — the utterance incites harm
* `vp` — this occasion qualifies for protection under the test

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* scope — `s ↔ ¬n`
* encounter — `l`
* response — `r → l`
* learning — `j ↔ (s ∨ r)`
* protection — `p ↔ j`

Initial goal G — `j`

* P1 (allow) — `(e ∧ h) ∧ (j ∧ ¬p)`
* P2 (forbid) — `n ∧ (j ∧ ¬r)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.FreeSpeech

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vn vs vl vr vj vp : Bool,
    ((vs == (!vn)) && vl && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj)) = true := by
  exact ⟨true, false, true, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vn vs vl vr vj vp : Bool,
    (((vs == (!vn)) && vl && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj)) &&
      (!vj)) = true := by
  exact ⟨true, false, true, false, false, false, by decide⟩

theorem r0_probe1_excluded (vn vs vl vr vj ve vh vp : Bool) :
    (((vs == (!vn)) && vl && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj)) &&
      ((ve && vh) && (vj && (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj ve vh vp; decide +kernel)

theorem r0_probe2_excluded (vn vs vl vr vj vp : Bool) :
    (((vs == (!vn)) && vl && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj)) && (vn
      && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj vp; decide +kernel)

-- Round 1. Set the familiar premise to ¬n.

theorem r1_premises_witness : ∃ vn vs vl vr vj vp : Bool,
    ((vs == (!vn)) && vl && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      (!vn)) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r1_conclusion_excluded (vn vs vl vr vj vp : Bool) :
    (((vs == (!vn)) && vl && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      (!vn)) && (!vj)) = false := by
  first
  | grind
  | (revert vn vs vl vr vj vp; decide +kernel)

theorem r1_probe1_excluded (vn vs vl vr vj ve vh vp : Bool) :
    (((vs == (!vn)) && vl && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      (!vn)) && ((ve && vh) && (vj && (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj ve vh vp; decide +kernel)

theorem r1_probe2_excluded (vn vs vl vr vj vp : Bool) :
    (((vs == (!vn)) && vl && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      (!vn)) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj vp; decide +kernel)

-- Round 2. Set the encounter premise to ¬l.

theorem r2_premises_witness : ∃ vn vs vl vr vj vp : Bool,
    ((vs == (!vn)) && (!vl) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      (!vn)) = true := by
  exact ⟨false, true, false, false, true, true, by decide⟩

theorem r2_conclusion_excluded (vn vs vl vr vj vp : Bool) :
    (((vs == (!vn)) && (!vl) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      (!vn)) && (!vj)) = false := by
  first
  | grind
  | (revert vn vs vl vr vj vp; decide +kernel)

theorem r2_probe1_excluded (vn vs vl vr vj ve vh vp : Bool) :
    (((vs == (!vn)) && (!vl) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      (!vn)) && ((ve && vh) && (vj && (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj ve vh vp; decide +kernel)

theorem r2_probe2_excluded (vn vs vl vr vj vp : Bool) :
    (((vs == (!vn)) && (!vl) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      (!vn)) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj vp; decide +kernel)

-- Round 3. Set the familiar premise to n.

theorem r3_premises_witness : ∃ vn vs vl vr vj vp : Bool,
    ((vs == (!vn)) && (!vl) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      vn) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vn vs vl vr vj vp : Bool,
    (((vs == (!vn)) && (!vl) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      vn) && (!vj)) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r3_probe1_excluded (vn vs vl vr vj ve vh vp : Bool) :
    (((vs == (!vn)) && (!vl) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      vn) && ((ve && vh) && (vj && (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj ve vh vp; decide +kernel)

theorem r3_probe2_excluded (vn vs vl vr vj vp : Bool) :
    (((vs == (!vn)) && (!vl) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) &&
      vn) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj vp; decide +kernel)

-- Round 4. Remove the encounter premise.

theorem r4_premises_witness : ∃ vn vs vl vr vj vp : Bool,
    ((vs == (!vn)) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) && vn) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vn vs vl vr vj vp : Bool,
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) && vn) &&
      (!vj)) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r4_probe1_excluded (vn vs vl vr vj ve vh vp : Bool) :
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) && vn) &&
      ((ve && vh) && (vj && (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj ve vh vp; decide +kernel)

theorem r4_probe2_excluded (vn vs vl vr vj vp : Bool) :
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vs || vr)) && (vp == vj) && vn) && (vn
      && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj vp; decide +kernel)

-- Round 5. Set the response premise to r ↔ l.

theorem r5_premises_witness : ∃ vn vs vl vr vj vp : Bool,
    ((vs == (!vn)) && (vr == vl) && (vj == (vs || vr)) && (vp == vj) && vn) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vn vs vl vr vj vp : Bool,
    (((vs == (!vn)) && (vr == vl) && (vj == (vs || vr)) && (vp == vj) && vn) && (!vj)) = true := by
  exact ⟨true, false, false, false, false, false, by decide⟩

theorem r5_probe1_excluded (vn vs vl vr vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vs || vr)) && (vp == vj) && vn) && ((ve
      && vh) && (vj && (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj ve vh vp; decide +kernel)

theorem r5_probe2_excluded (vn vs vl vr vj vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vs || vr)) && (vp == vj) && vn) && (vn &&
      (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj vp; decide +kernel)

-- Round 6. Set the encounter premise to l.

theorem r6_premises_witness : ∃ vn vs vl vr vj vp : Bool,
    ((vs == (!vn)) && (vr == vl) && (vj == (vs || vr)) && (vp == vj) && vn && vl) = true := by
  exact ⟨true, false, true, true, true, true, by decide⟩

theorem r6_conclusion_excluded (vn vs vl vr vj vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vs || vr)) && (vp == vj) && vn && vl) &&
      (!vj)) = false := by
  first
  | grind
  | (revert vn vs vl vr vj vp; decide +kernel)

theorem r6_probe1_excluded (vn vs vl vr vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vs || vr)) && (vp == vj) && vn && vl) &&
      ((ve && vh) && (vj && (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj ve vh vp; decide +kernel)

theorem r6_probe2_excluded (vn vs vl vr vj vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vs || vr)) && (vp == vj) && vn && vl) &&
      (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vj vp; decide +kernel)

-- Round 7. Set the learning premise to j ↔ (u ∧ (s ∨ r)).

theorem r7_premises_witness : ∃ vn vs vl vr vu vj vp : Bool,
    ((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == vj) && vn &&
      vl) = true := by
  exact ⟨true, false, true, true, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vn vs vl vr vu vj vp : Bool,
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == vj) && vn &&
      vl) && (!vj)) = true := by
  exact ⟨true, false, true, true, false, false, false, by decide⟩

theorem r7_probe1_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == vj) && vn &&
      vl) && ((ve && vh) && (vj && (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

theorem r7_probe2_excluded (vn vs vl vr vu vj vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == vj) && vn &&
      vl) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj vp; decide +kernel)

-- Round 8. Set the uptake premise to u.

theorem r8_premises_witness : ∃ vn vs vl vr vu vj vp : Bool,
    ((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == vj) && vn &&
      vl && vu) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r8_conclusion_excluded (vn vs vl vr vu vj vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == vj) && vn &&
      vl && vu) && (!vj)) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj vp; decide +kernel)

theorem r8_probe1_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == vj) && vn &&
      vl && vu) && ((ve && vh) && (vj && (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

theorem r8_probe2_excluded (vn vs vl vr vu vj vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == vj) && vn &&
      vl && vu) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj vp; decide +kernel)

-- Round 9. Set the protection premise to p ↔ (j ∧ ¬h).

theorem r9_premises_witness : ∃ vn vs vl vr vu vj vh vp : Bool,
    ((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu) = true := by
  exact ⟨true, false, true, true, true, true, true, false, by decide⟩

theorem r9_conclusion_excluded (vn vs vl vr vu vj vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu) && (!vj)) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj vh vp; decide +kernel)

theorem r9_probe1_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu) && ((ve && vh) && (vj && (!vp)))) = true := by
  exact ⟨true, false, true, true, true, true, true, true, false, by decide⟩

theorem r9_probe2_excluded (vn vs vl vr vu vj vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj vh vp; decide +kernel)

-- Round 10. Test the goal p.

theorem r10_premises_witness : ∃ vn vs vl vr vu vj vh vp : Bool,
    ((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu) = true := by
  exact ⟨true, false, true, true, true, true, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ vn vs vl vr vu vj vh vp : Bool,
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu) && (!vp)) = true := by
  exact ⟨true, false, true, true, true, true, true, false, by decide⟩

theorem r10_original_excluded (vn vs vl vr vu vj vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu) && (!vj)) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj vh vp; decide +kernel)

theorem r10_probe1_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu) && ((ve && vh) && (vj && (!vp)))) = true := by
  exact ⟨true, false, true, true, true, true, true, true, false, by decide⟩

theorem r10_probe2_excluded (vn vs vl vr vu vj vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj vh vp; decide +kernel)

-- Round 11. Set the context premise to h → e.

theorem r11_premises_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    ((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve)) = true := by
  exact ⟨true, false, true, true, true, true, true, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve)) && (!vp)) = true := by
  exact ⟨true, false, true, true, true, true, true, true, false, by decide⟩

theorem r11_original_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve)) && (!vj)) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

theorem r11_probe1_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve)) && ((ve && vh) && (vj && (!vp)))) = true := by
  exact ⟨true, false, true, true, true, true, true, true, false, by decide⟩

theorem r11_probe2_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve)) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

-- Round 12. Set the setting premise to e.

theorem r12_premises_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    ((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && ve) = true := by
  exact ⟨true, false, true, true, true, true, true, true, false, by decide⟩

theorem r12_conclusion_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && ve) && (!vp)) = true := by
  exact ⟨true, false, true, true, true, true, true, true, false, by decide⟩

theorem r12_original_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && ve) && (!vj)) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

theorem r12_probe1_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && ve) && ((ve && vh) && (vj &&
      (!vp)))) = true := by
  exact ⟨true, false, true, true, true, true, true, true, false, by decide⟩

theorem r12_probe2_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && ve) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

-- Round 13. Set the setting premise to ¬e.

theorem r13_premises_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    ((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) = true := by
  exact ⟨true, false, true, true, true, true, false, false, true, by decide⟩

theorem r13_conclusion_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && (!vp)) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

theorem r13_original_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && (!vj)) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

theorem r13_probe1_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && ((ve && vh) && (vj &&
      (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

theorem r13_probe2_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && (vr == vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

-- Round 14. Set the response premise to r → l.

theorem r14_premises_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    ((vs == (!vn)) && ((!vr) || vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, false, by decide⟩

theorem r14_conclusion_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && (!vp)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, false, by decide⟩

theorem r14_original_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && (!vj)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, false, by decide⟩

theorem r14_probe1_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && ((ve && vh) && (vj &&
      (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

theorem r14_probe2_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

-- Round 15. Test the goal j → p.

theorem r15_premises_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    ((vs == (!vn)) && ((!vr) || vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, false, by decide⟩

theorem r15_conclusion_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && (!((!vj) || vp))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

theorem r15_original_witness : ∃ vn vs vl vr vu vj ve vh vp : Bool,
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && (!vj)) = true := by
  exact ⟨true, false, true, false, true, false, false, false, false, by decide⟩

theorem r15_probe1_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && ((ve && vh) && (vj &&
      (!vp)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

theorem r15_probe2_excluded (vn vs vl vr vu vj ve vh vp : Bool) :
    (((vs == (!vn)) && ((!vr) || vl) && (vj == (vu && (vs || vr))) && (vp == (vj &&
      (!vh))) && vn && vl && vu && ((!vh) || ve) && (!ve)) && (vn && (vj && (!vr)))) = false := by
  first
  | grind
  | (revert vn vs vl vr vu vj ve vh vp; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vj : Bool,
    (vj) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vj ve vh vp : Bool,
    (((ve && vh) && (vj && (!vp)))) = true := by
  exact ⟨true, true, true, false, by decide⟩

theorem p2_possible : ∃ vn vr vj : Bool,
    ((!(vn && (vj && (!vr))))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vj ve vh vp : Bool,
    (vj && ((ve && vh) && (vj && (!vp)))) = true := by
  exact ⟨true, true, true, false, by decide⟩

theorem g_p2_possible : ∃ vn vr vj : Bool,
    (vj && (!(vn && (vj && (!vr))))) = true := by
  exact ⟨false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vn vr vj ve vh vp : Bool,
    ((!(vn && (vj && (!vr)))) && ((ve && vh) && (vj && (!vp)))) = true := by
  exact ⟨false, false, true, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vn vr vj ve vh vp : Bool,
    (vj && (!(vn && (vj && (!vr)))) && ((ve && vh) && (vj && (!vp)))) = true := by
  exact ⟨false, false, true, true, true, false, by decide⟩

end Philosophy.Tests.Boolean.FreeSpeech
