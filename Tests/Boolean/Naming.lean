module

import Init

/-!
# Kripke · Names and descriptions

Can a marker for a world expose a role switch hidden by reversal?

Root and two alternatives are accessible. A property holds of the name at root and left, of the
moving teacher at root and right. A world marker applies equally to either individual there.
Test two existential modal conjunctions.

## Boolean variables

* `vr` — root marked
* `vl` — left marked
* `vt` — right marked
* `vk` — description anchored to actual teacher
* `va` — marked positive property possible for name
* `vb` — marked positive property possible for description
* `vc` — marked negative property possible for name
* `vd` — marked negative property possible for description

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* teacher — `¬k`
* marker — `(¬r ∧ (¬l ∧ ¬t))`
* positive — `((a ↔ (r ∨ l)) ∧ (b ↔ (r ∨ ((k ∧ l) ∨ (¬k ∧ t)))))`
* negative — `((c ↔ t) ∧ (d ↔ ((k ∧ t) ∨ (¬k ∧ l))))`

Initial goal G — `¬(a ↔ b)`

* P1 (allow) — `(¬k ∧ ((l ∧ t) ∧ ((a ↔ b) ∧ (c ↔ d))))`
* P2 (forbid) — `(k ∧ (¬(a ↔ b) ∨ ¬(c ↔ d)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Naming

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!vk) && ((!vr) && ((!vl) && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && ((!vr) && ((!vl) && (!vt))) && ((va == (vr || vl)) && (vb == (vr ||
      ((vk && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk)
      && vl))))) && (!(!(va == vb)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r0_probe1_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && ((!vl) && (!vt))) && ((va == (vr || vl)) && (vb == (vr ||
      ((vk && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk)
      && vl))))) && ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r0_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && ((!vl) && (!vt))) && ((va == (vr || vl)) && (vb == (vr ||
      ((vk && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk)
      && vl))))) && (vk && ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 1. Set the marker premise to (¬r ∧ (l ∨ t)).

theorem r1_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!vk) && ((!vr) && (vl || vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) = true := by
  exact ⟨false, false, true, false, false, true, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && ((!vr) && (vl || vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!(!(va == vb)))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r1_probe1_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && ((!vr) && (vl || vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r1_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl || vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (vk && ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 2. Set the marker premise to (¬r ∧ (l ∧ t)).

theorem r2_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!vk) && ((!vr) && (vl && vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && ((!vr) && (vl && vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!(!(va == vb)))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r2_probe1_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && ((!vr) && (vl && vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r2_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl && vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (vk && ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 3. Test the goal ((a ↔ b) ∧ (c ↔ d)).

theorem r3_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!vk) && ((!vr) && (vl && vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r3_conclusion_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl && vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!((va == vb) && (vc == vd)))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r3_original_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && ((!vr) && (vl && vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!(!(va == vb)))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r3_probe1_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && ((!vr) && (vl && vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r3_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl && vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (vk && ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 4. Set the marker premise to (¬r ∧ (l ∧ ¬t)).

theorem r4_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!vk) && ((!vr) && (vl && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) = true := by
  exact ⟨false, true, false, false, true, false, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && ((!vr) && (vl && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!((va == vb) && (vc == vd)))) = true := by
  exact ⟨false, true, false, false, true, false, false, true, by decide⟩

theorem r4_original_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!(!(va == vb)))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r4_probe1_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r4_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (vk && ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 5. Test the goal (a ∧ ¬b).

theorem r5_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!vk) && ((!vr) && (vl && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) = true := by
  exact ⟨false, true, false, false, true, false, false, true, by decide⟩

theorem r5_conclusion_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!(va && (!vb)))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r5_original_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!(!(va == vb)))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r5_probe1_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r5_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (vl && (!vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (vk && ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 6. Set the marker premise to (¬r ∧ ¬(l ↔ t)).

theorem r6_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!vk) && ((!vr) && (!(vl == vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) = true := by
  exact ⟨false, false, true, false, false, true, true, false, by decide⟩

theorem r6_conclusion_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && ((!vr) && (!(vl == vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!(va && (!vb)))) = true := by
  exact ⟨false, false, true, false, false, true, true, false, by decide⟩

theorem r6_original_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (!(vl == vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!(!(va == vb)))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r6_probe1_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (!(vl == vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r6_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (!(vl == vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (vk && ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 7. Test the goal ¬(a ↔ b).

theorem r7_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!vk) && ((!vr) && (!(vl == vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk &&
      vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) = true := by
  exact ⟨false, false, true, false, false, true, true, false, by decide⟩

theorem r7_conclusion_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (!(vl == vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (!(!(va == vb)))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r7_probe1_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (!(vl == vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r7_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && ((!vr) && (!(vl == vt))) && ((va == (vr || vl)) && (vb == (vr || ((vk
      && vl) || ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) &&
      vl))))) && (vk && ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 8. Set the marker premise to ¬(l ↔ t).

theorem r8_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!vk) && (!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) ||
      ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) = true := by
  exact ⟨false, false, true, false, false, true, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && (!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) ||
      ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) &&
      (!(!(va == vb)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r8_probe1_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && (!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) ||
      ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) &&
      ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r8_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && (!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) ||
      ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) &&
      (vk && ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 9. Test the goal ¬(c ↔ d).

theorem r9_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!vk) && (!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) ||
      ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) = true := by
  exact ⟨false, false, true, false, false, true, true, false, by decide⟩

theorem r9_conclusion_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && (!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) ||
      ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) &&
      (!(!(vc == vd)))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r9_original_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!vk) && (!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) ||
      ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) &&
      (!(!(va == vb)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r9_probe1_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && (!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) ||
      ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) &&
      ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r9_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!vk) && (!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) ||
      ((!vk) && vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) &&
      (vk && ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 10. Remove the teacher premise.

theorem r10_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (!(!(vc ==
      vd)))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r10_original_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (!(!(va ==
      vb)))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r10_probe1_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && ((!vk) &&
      ((vl && vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r10_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (vk &&
      ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 11. Test the goal ((c ↔ d) ↔ k).

theorem r11_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r11_conclusion_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (!((vc ==
      vd) == vk))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r11_original_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (!(!(va ==
      vb)))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r11_probe1_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && ((!vk) &&
      ((vl && vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r11_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((!(vl == vt)) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (vk &&
      ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 12. Set the marker premise to (l ∨ t).

theorem r12_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((vl || vt) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((vl || vt) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (!((vc ==
      vd) == vk))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r12_original_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((vl || vt) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (!(!(va ==
      vb)))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r12_probe1_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((vl || vt) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && ((!vk) &&
      ((vl && vt) && ((va == vb) && (vc == vd))))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r12_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((vl || vt) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (vk &&
      ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Round 13. Test the goal ((c ↔ d) ↔ (k ∨ (l ↔ t))).

theorem r13_premises_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    ((vl || vt) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r13_conclusion_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((vl || vt) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (!((vc ==
      vd) == (vk || (vl == vt))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

theorem r13_original_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((vl || vt) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (!(!(va ==
      vb)))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r13_probe1_witness : ∃ vr vl vt vk va vb vc vd : Bool,
    (((vl || vt) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && ((!vk) &&
      ((vl && vt) && ((va == vb) && (vc == vd))))) = true := by
  exact ⟨false, true, true, false, true, true, true, true, by decide⟩

theorem r13_probe2_excluded (vr vl vt vk va vb vc vd : Bool) :
    (((vl || vt) && ((va == (vr || vl)) && (vb == (vr || ((vk && vl) || ((!vk) &&
      vt))))) && ((vc == vt) && (vd == ((vk && vt) || ((!vk) && vl))))) && (vk &&
      ((!(va == vb)) || (!(vc == vd))))) = false := by
  first
  | grind
  | (revert vr vl vt vk va vb vc vd; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb : Bool,
    ((!(va == vb))) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_for_p1_possible : ∃ vl vt vk va vb vc vd : Bool,
    (((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem p2_possible : ∃ vk va vb vc vd : Bool,
    ((!(vk && ((!(va == vb)) || (!(vc == vd)))))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vl vt vk va vb vc vd : Bool) :
    ((!(va == vb)) && ((!vk) && ((vl && vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vl vt vk va vb vc vd; decide +kernel)

theorem g_p2_possible : ∃ vk va vb vc vd : Bool,
    ((!(va == vb)) && (!(vk && ((!(va == vb)) || (!(vc == vd)))))) = true := by
  exact ⟨false, true, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vl vt vk va vb vc vd : Bool,
    ((!(vk && ((!(va == vb)) || (!(vc == vd))))) && ((!vk) && ((vl && vt) && ((va ==
      vb) && (vc == vd))))) = true := by
  exact ⟨true, true, false, false, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vl vt vk va vb vc vd : Bool) :
    ((!(va == vb)) && (!(vk && ((!(va == vb)) || (!(vc == vd))))) && ((!vk) && ((vl &&
      vt) && ((va == vb) && (vc == vd))))) = false := by
  first
  | grind
  | (revert vl vt vk va vb vc vd; decide +kernel)

end Philosophy.Tests.Boolean.Naming
