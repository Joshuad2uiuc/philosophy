module

import Init

/-!
# Ryle · The intellectualist regress

Does changing the sign alone change the movement?

One opener facing push and pull signs paired with a lamp. Ordinary trials lack an emergency
signal. Two separate emergency trials give the lamp priority. No claim about internal
representation.

## Boolean variables

* `va` — push on aligned push
* `vb` — pull on aligned pull
* `vc` — push on push sign with pull lamp
* `vd` — pull on pull sign with push lamp
* `ve` — obey lamp on first emergency conflict
* `vf` — obey lamp on second emergency conflict
* `vg` — recite the instruction correctly
* `vh` — follow a trainer’s hand whenever it differs from the sign

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* ordinary — `a ∧ b`

Initial goal G — `c ∧ d`

* P1 (allow) — `((c ∧ d) ∧ (e ∧ f)) ∧ ¬g`
* P2 (forbid) — `(c ∧ d) ∧ h`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.IntellectualistRegress

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb : Bool,
    ((va && vb)) = true := by
  exact ⟨true, true, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd : Bool,
    (((va && vb)) && (!(vc && vd))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((va && vb)) && (((vc && vd) && (ve && vf)) && (!vg))) = true := by
  exact ⟨true, true, true, true, true, true, false, by decide⟩

theorem r0_probe2_witness : ∃ va vb vc vd vh : Bool,
    (((va && vb)) && ((vc && vd) && vh)) = true := by
  exact ⟨true, true, true, true, true, by decide⟩

-- Round 1. Set the recital premise to g.

theorem r1_premises_witness : ∃ va vb vg : Bool,
    ((va && vb) && vg) = true := by
  exact ⟨true, true, true, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd vg : Bool,
    (((va && vb) && vg) && (!(vc && vd))) = true := by
  exact ⟨true, true, false, false, true, by decide⟩

theorem r1_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    (((va && vb) && vg) && (((vc && vd) && (ve && vf)) && (!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r1_probe2_witness : ∃ va vb vc vd vg vh : Bool,
    (((va && vb) && vg) && ((vc && vd) && vh)) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

-- Round 2. Set the push premise to a → c.

theorem r2_premises_witness : ∃ va vb vc vg : Bool,
    ((va && vb) && vg && ((!va) || vc)) = true := by
  exact ⟨true, true, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd vg : Bool,
    (((va && vb) && vg && ((!va) || vc)) && (!(vc && vd))) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

theorem r2_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    (((va && vb) && vg && ((!va) || vc)) && (((vc && vd) && (ve && vf)) && (!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r2_probe2_witness : ∃ va vb vc vd vg vh : Bool,
    (((va && vb) && vg && ((!va) || vc)) && ((vc && vd) && vh)) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

-- Round 3. Set the pull premise to b → d.

theorem r3_premises_witness : ∃ va vb vc vd vg : Bool,
    ((va && vb) && vg && ((!va) || vc) && ((!vb) || vd)) = true := by
  exact ⟨true, true, true, true, true, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd)) && (!(vc && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vg; decide +kernel)

theorem r3_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd)) && (((vc && vd) && (ve &&
      vf)) && (!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r3_probe2_witness : ∃ va vb vc vd vg vh : Bool,
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd)) && ((vc && vd) && vh)) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

-- Round 4. Test the goal (c ∧ d) ∧ (¬e ∧ ¬f).

theorem r4_premises_witness : ∃ va vb vc vd vg : Bool,
    ((va && vb) && vg && ((!va) || vc) && ((!vb) || vd)) = true := by
  exact ⟨true, true, true, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd)) && (!((vc && vd) && ((!ve)
      && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r4_original_excluded (va vb vc vd vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd)) && (!(vc && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vg; decide +kernel)

theorem r4_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd)) && (((vc && vd) && (ve &&
      vf)) && (!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r4_probe2_witness : ∃ va vb vc vd vg vh : Bool,
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd)) && ((vc && vd) && vh)) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

-- Round 5. Set the safety premise to e.

theorem r5_premises_witness : ∃ va vb vc vd ve vg : Bool,
    ((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve) && (!((vc && vd) &&
      ((!ve) && (!vf))))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r5_original_excluded (va vb vc vd ve vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve) && (!(vc && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vg; decide +kernel)

theorem r5_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve) && (((vc && vd) && (ve
      && vf)) && (!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r5_probe2_witness : ∃ va vb vc vd ve vg vh : Bool,
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve) && ((vc && vd) && vh)) = true := by
  exact ⟨true, true, true, true, true, true, true, by decide⟩

-- Round 6. Test the goal (c ∧ d) ∧ (e ∧ f).

theorem r6_premises_witness : ∃ va vb vc vd ve vg : Bool,
    ((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve) && (!((vc && vd) &&
      (ve && vf)))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem r6_original_excluded (va vb vc vd ve vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve) && (!(vc && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vg; decide +kernel)

theorem r6_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve) && (((vc && vd) && (ve
      && vf)) && (!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r6_probe2_witness : ∃ va vb vc vd ve vg vh : Bool,
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve) && ((vc && vd) && vh)) = true := by
  exact ⟨true, true, true, true, true, true, true, by decide⟩

-- Round 7. Set the parity premise to (e ∧ b) → f.

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) ||
      vf)) = true := by
  exact ⟨true, true, true, true, true, true, true, by decide⟩

theorem r7_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) ||
      vf)) && (!((vc && vd) && (ve && vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r7_original_excluded (va vb vc vd ve vf vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) ||
      vf)) && (!(vc && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r7_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) ||
      vf)) && (((vc && vd) && (ve && vf)) && (!vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r7_probe2_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && vg && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) ||
      vf)) && ((vc && vd) && vh)) = true := by
  exact ⟨true, true, true, true, true, true, true, true, by decide⟩

-- Round 8. Remove the recital premise.

theorem r8_premises_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf)) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd ve vf : Bool) :
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf)) &&
      (!((vc && vd) && (ve && vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r8_original_excluded (va vb vc vd ve vf : Bool) :
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf)) &&
      (!(vc && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r8_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf)) &&
      (((vc && vd) && (ve && vf)) && (!vg))) = true := by
  exact ⟨true, true, true, true, true, true, false, by decide⟩

theorem r8_probe2_witness : ∃ va vb vc vd ve vf vh : Bool,
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf)) &&
      ((vc && vd) && vh)) = true := by
  exact ⟨true, true, true, true, true, true, true, by decide⟩

-- Round 9. Test the goal ((c ∧ d) ∧ (e ∧ f)) ∧ ¬h.

theorem r9_premises_witness : ∃ va vb vc vd ve vf : Bool,
    ((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf)) = true := by
  exact ⟨true, true, true, true, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vh : Bool,
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf)) &&
      (!(((vc && vd) && (ve && vf)) && (!vh)))) = true := by
  exact ⟨true, true, true, true, true, true, true, by decide⟩

theorem r9_original_excluded (va vb vc vd ve vf : Bool) :
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf)) &&
      (!(vc && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf; decide +kernel)

theorem r9_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf)) &&
      (((vc && vd) && (ve && vf)) && (!vg))) = true := by
  exact ⟨true, true, true, true, true, true, false, by decide⟩

theorem r9_probe2_witness : ∃ va vb vc vd ve vf vh : Bool,
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf)) &&
      ((vc && vd) && vh)) = true := by
  exact ⟨true, true, true, true, true, true, true, by decide⟩

-- Round 10. Set the probe premise to h → ¬c.

theorem r10_premises_witness : ∃ va vb vc vd ve vf vh : Bool,
    ((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf) &&
      ((!vh) || (!vc))) = true := by
  exact ⟨true, true, true, true, true, true, false, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd ve vf vh : Bool) :
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf) &&
      ((!vh) || (!vc))) && (!(((vc && vd) && (ve && vf)) && (!vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vh; decide +kernel)

theorem r10_original_excluded (va vb vc vd ve vf vh : Bool) :
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf) &&
      ((!vh) || (!vc))) && (!(vc && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vh; decide +kernel)

theorem r10_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf) &&
      ((!vh) || (!vc))) && (((vc && vd) && (ve && vf)) && (!vg))) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r10_probe2_excluded (va vb vc vd ve vf vh : Bool) :
    (((va && vb) && ((!va) || vc) && ((!vb) || vd) && ve && ((!(ve && vb)) || vf) &&
      ((!vh) || (!vc))) && ((vc && vd) && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vh; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vc vd : Bool,
    ((vc && vd)) = true := by
  exact ⟨true, true, by decide⟩

theorem p1_for_p1_possible : ∃ vc vd ve vf vg : Bool,
    ((((vc && vd) && (ve && vf)) && (!vg))) = true := by
  exact ⟨true, true, true, true, false, by decide⟩

theorem p2_possible : ∃ vc vd vh : Bool,
    ((!((vc && vd) && vh))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vc vd ve vf vg : Bool,
    ((vc && vd) && (((vc && vd) && (ve && vf)) && (!vg))) = true := by
  exact ⟨true, true, true, true, false, by decide⟩

theorem g_p2_possible : ∃ vc vd vh : Bool,
    ((vc && vd) && (!((vc && vd) && vh))) = true := by
  exact ⟨true, true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vc vd ve vf vg vh : Bool,
    ((!((vc && vd) && vh)) && (((vc && vd) && (ve && vf)) && (!vg))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vc vd ve vf vg vh : Bool,
    ((vc && vd) && (!((vc && vd) && vh)) && (((vc && vd) && (ve && vf)) && (!vg))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

end Philosophy.Tests.Boolean.IntellectualistRegress
