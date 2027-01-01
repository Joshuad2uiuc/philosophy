module

import Init

/-!
# Hegel · Sense-certainty

Can two identical noon reports be explained by an earlier inscription?

Two readings report whether it is night. The loose control uses truthful playback. Eligible
origins are one or two prior nights, an optional prior daytime and, in the loose control, the
first consultation itself. A stored explanation must reproduce both truth values from the same
origin.

## Boolean variables

* `va` — first report says night
* `vb` — second report says night
* `vn` — one prior night eligible
* `vm` — another prior night eligible
* `vd` — prior daytime eligible
* `vc` — first consultation may serve as origin
* `vu` — first prior night fits both reports
* `vv` — second prior night fits both reports
* `vw` — some stored origin fits both reports

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* nights — `n`
* first — `u ↔ (n ∧ (a ∧ b))`
* second — `v ↔ (m ∧ (a ∧ b))`
* fit — `w ↔ ((u ∨ v) ∨ ((d ∧ (¬a ∧ ¬b)) ∨ (c ∧ (a ↔ b))))`
* loose — `c`

Initial goal G — `(a ↔ b) → w`

* P1 (allow) — `(¬c ∧ (u ∧ v)) ∧ w`
* P2 (forbid) — `((¬c ∧ ¬d) ∧ (¬a ∧ ¬b)) ∧ w`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.SenseCertainty

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && vc) = true := by
  exact ⟨true, false, true, false, false, true, false, false, false, by decide⟩

theorem r0_conclusion_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && vc) && (!((!(va ==
      vb)) || vw))) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r0_probe1_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && vc) && (((!vc) &&
      (vu && vv)) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r0_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && vc) && ((((!vc) &&
      (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 1. Set the loose premise to ¬c.

theorem r1_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc)) && (!((!(va
      == vb)) || vw))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc)) && (((!vc)
      && (vu && vv)) && vw)) = true := by
  exact ⟨true, true, true, true, false, false, true, true, true, by decide⟩

theorem r1_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc)) && ((((!vc)
      && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 2. Set the noon premise to ¬a ∧ ¬b.

theorem r2_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb))) && (!((!(va == vb)) || vw))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r2_probe1_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb))) && (((!vc) && (vu && vv)) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r2_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb))) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 3. Set the archive premise to ¬d.

theorem r3_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd)) && (!((!(va == vb)) || vw))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r3_probe1_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd)) && (((!vc) && (vu && vv)) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r3_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd)) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 4. Set the secondnight premise to m.

theorem r4_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd) && vm) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd) && vm) && (!((!(va == vb)) || vw))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r4_probe1_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd) && vm) && (((!vc) && (vu && vv)) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r4_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd) && vm) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 5. Test the goal (a ↔ b) ∧ ¬w.

theorem r5_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd) && vm) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r5_conclusion_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd) && vm) && (!((va == vb) && (!vw)))) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r5_original_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd) && vm) && (!((!(va == vb)) || vw))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r5_probe1_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd) && vm) && (((!vc) && (vu && vv)) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r5_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && (!vd) && vm) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 6. Set the archive premise to d.

theorem r6_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && vd && vm) = true := by
  exact ⟨false, false, true, true, true, false, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && vd && vm) && (!((va == vb) && (!vw)))) = true := by
  exact ⟨false, false, true, true, true, false, false, false, true, by decide⟩

theorem r6_original_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && vd && vm) && (!((!(va == vb)) || vw))) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r6_probe1_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && vd && vm) && (((!vc) && (vu && vv)) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r6_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && vd && vm) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 7. Test the goal w.

theorem r7_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && vd && vm) = true := by
  exact ⟨false, false, true, true, true, false, false, false, true, by decide⟩

theorem r7_conclusion_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && vd && vm) && (!vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r7_original_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && vd && vm) && (!((!(va == vb)) || vw))) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r7_probe1_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && vd && vm) && (((!vc) && (vu && vv)) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r7_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && ((!va) &&
      (!vb)) && vd && vm) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 8. Set the noon premise to a ∧ b.

theorem r8_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && vd && vm) = true := by
  exact ⟨true, true, true, true, true, false, true, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && vd && vm) && (!vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r8_original_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && vd && vm) && (!((!(va == vb)) || vw))) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r8_probe1_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && vd && vm) && (((!vc) && (vu && vv)) && vw)) = true := by
  exact ⟨true, true, true, true, true, false, true, true, true, by decide⟩

theorem r8_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && vd && vm) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 9. Test the goal w ∧ ¬(u ∧ v).

theorem r9_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && vd && vm) = true := by
  exact ⟨true, true, true, true, true, false, true, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && vd && vm) && (!(vw && (!(vu && vv))))) = true := by
  exact ⟨true, true, true, true, true, false, true, true, true, by decide⟩

theorem r9_original_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && vd && vm) && (!((!(va == vb)) || vw))) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r9_probe1_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && vd && vm) && (((!vc) && (vu && vv)) && vw)) = true := by
  exact ⟨true, true, true, true, true, false, true, true, true, by decide⟩

theorem r9_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && vd && vm) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 10. Set the archive premise to ¬d.

theorem r10_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && (!vd) && vm) = true := by
  exact ⟨true, true, true, true, false, false, true, true, true, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && (!vd) && vm) && (!(vw && (!(vu && vv))))) = true := by
  exact ⟨true, true, true, true, false, false, true, true, true, by decide⟩

theorem r10_original_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && (!vd) && vm) && (!((!(va == vb)) || vw))) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r10_probe1_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && (!vd) && vm) && (((!vc) && (vu && vv)) && vw)) = true := by
  exact ⟨true, true, true, true, false, false, true, true, true, by decide⟩

theorem r10_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && (!vd) && vm) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 11. Set the secondnight premise to ¬m.

theorem r11_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && (!vd) && (!vm)) = true := by
  exact ⟨true, true, true, false, false, false, true, false, true, by decide⟩

theorem r11_conclusion_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && (!vd) && (!vm)) && (!(vw && (!(vu && vv))))) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r11_original_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && (!vd) && (!vm)) && (!((!(va == vb)) || vw))) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r11_probe1_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && (!vd) && (!vm)) && (((!vc) && (vu && vv)) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r11_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (va && vb)
      && (!vd) && (!vm)) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 12. Remove the noon premise.

theorem r12_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (!vd) &&
      (!vm)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (!vd) &&
      (!vm)) && (!(vw && (!(vu && vv))))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r12_original_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (!vd) &&
      (!vm)) && (!((!(va == vb)) || vw))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r12_probe1_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (!vd) &&
      (!vm)) && (((!vc) && (vu && vv)) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r12_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (!vd) &&
      (!vm)) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Round 13. Test the goal w ↔ (a ∧ b).

theorem r13_premises_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    (vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (!vd) &&
      (!vm)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r13_conclusion_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (!vd) &&
      (!vm)) && (!(vw == (va && vb)))) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r13_original_witness : ∃ va vb vn vm vd vc vu vv vw : Bool,
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (!vd) &&
      (!vm)) && (!((!(va == vb)) || vw))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, false, by decide⟩

theorem r13_probe1_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (!vd) &&
      (!vm)) && (((!vc) && (vu && vv)) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

theorem r13_probe2_excluded (va vb vn vm vd vc vu vv vw : Bool) :
    ((vn && (vu == (vn && (va && vb))) && (vv == (vm && (va && vb))) && (vw == ((vu ||
      vv) || ((vd && ((!va) && (!vb))) || (vc && (va == vb))))) && (!vc) && (!vd) &&
      (!vm)) && ((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) = false := by
  first
  | grind
  | (revert va vb vn vm vd vc vu vv vw; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb vw : Bool,
    (((!(va == vb)) || vw)) = true := by
  exact ⟨true, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vc vu vv vw : Bool,
    ((((!vc) && (vu && vv)) && vw)) = true := by
  exact ⟨false, true, true, true, by decide⟩

theorem p2_possible : ∃ va vb vd vc vw : Bool,
    ((!((((!vc) && (!vd)) && ((!va) && (!vb))) && vw))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vu vv vw : Bool,
    (((!(va == vb)) || vw) && (((!vc) && (vu && vv)) && vw)) = true := by
  exact ⟨false, false, false, true, true, true, by decide⟩

theorem g_p2_possible : ∃ va vb vd vc vw : Bool,
    (((!(va == vb)) || vw) && (!((((!vc) && (!vd)) && ((!va) && (!vb))) && vw))) = true := by
  exact ⟨true, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vd vc vu vv vw : Bool,
    ((!((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) && (((!vc) && (vu && vv)) &&
      vw)) = true := by
  exact ⟨true, false, false, false, true, true, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vd vc vu vv vw : Bool,
    (((!(va == vb)) || vw) && (!((((!vc) && (!vd)) && ((!va) && (!vb))) && vw)) &&
      (((!vc) && (vu && vv)) && vw)) = true := by
  exact ⟨true, false, false, false, true, true, true, by decide⟩

end Philosophy.Tests.Boolean.SenseCertainty
