module

import Init

/-!
# Gettier · Justified true belief

When can a fallible city report rescue the Ford disjunction?

Brown really is in Barcelona. Smith sees an apparently owned rental and a true report. Errors
below preserve the relevant cue but falsify both disjuncts. Two neighborhoods and two candidate
routes are compared.

## Boolean variables

* `vc` — car route used
* `vr` — report route used
* `vt` — report trusted
* `vf` — nearby car error
* `vn` — nearby report error
* `vd` — distant report error
* `vk` — distant car error

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* choice — `(c ∨ r)`
* trust — `r → t`
* miss — `f`
* remote — `d`
* local — `¬n`

Initial goal G — `((c ∧ ¬f) ∨ (r ∧ ¬n))`

* P1 (allow) — `((c ∧ ¬r) ∧ (t ∧ (f ∧ ¬n)))`
* P2 (allow) — `((c ∧ r) ∧ ((f ∧ ¬n) ∧ d))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Gettier

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && vd && (!vn)) = true := by
  exact ⟨true, false, false, true, false, true, by decide⟩

theorem r0_conclusion_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn)) && (!((vc && (!vf)) || (vr &&
      (!vn))))) = true := by
  exact ⟨true, false, false, true, false, true, by decide⟩

theorem r0_probe1_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn)) && ((vc && (!vr)) && (vt &&
      (vf && (!vn))))) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r0_probe2_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn)) && ((vc && vr) && ((vf &&
      (!vn)) && vd))) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

-- Round 1. Set the acceptance premise to t.

theorem r1_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r1_conclusion_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt) && (!((vc && (!vf)) ||
      (vr && (!vn))))) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r1_probe1_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt) && ((vc && (!vr)) && (vt
      && (vf && (!vn))))) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r1_probe2_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt) && ((vc && vr) && ((vf
      && (!vn)) && vd))) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

-- Round 2. Set the routes premise to ¬r.

theorem r2_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vr)) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vr)) && (!((vc &&
      (!vf)) || (vr && (!vn))))) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r2_probe1_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vr)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r2_probe2_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vr)) && ((vc && vr)
      && ((vf && (!vn)) && vd))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

-- Round 3. Test the goal ((¬f) ∨ (t ∧ ¬n)).

theorem r3_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vr)) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r3_conclusion_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vr)) && (!((!vf) ||
      (vt && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r3_original_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vr)) && (!((vc &&
      (!vf)) || (vr && (!vn))))) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r3_probe1_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vr)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r3_probe2_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vr)) && ((vc && vr)
      && ((vf && (!vn)) && vd))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

-- Round 4. Set the routes premise to (c ∧ r).

theorem r4_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

theorem r4_conclusion_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) &&
      (!((!vf) || (vt && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r4_original_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) && (!((vc
      && (!vf)) || (vr && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r4_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r4_probe2_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) && ((vc &&
      vr) && ((vf && (!vn)) && vd))) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

-- Round 5. Test the goal ((c ∧ ¬f) ∨ (r ∧ ¬n)).

theorem r5_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

theorem r5_conclusion_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) && (!((vc
      && (!vf)) || (vr && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r5_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r5_probe2_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) && ((vc &&
      vr) && ((vf && (!vn)) && vd))) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

-- Round 6. Test the goal ((c → ¬f) ∧ (r → ¬n)).

theorem r6_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) &&
      (!(((!vc) || (!vf)) && ((!vr) || (!vn))))) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

theorem r6_original_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) && (!((vc
      && (!vf)) || (vr && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r6_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r6_probe2_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (vc && vr)) && ((vc &&
      vr) && ((vf && (!vn)) && vd))) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

-- Round 7. Set the routes premise to ¬c.

theorem r7_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vc)) = true := by
  exact ⟨false, true, true, true, false, true, by decide⟩

theorem r7_conclusion_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vc)) && (!(((!vc) ||
      (!vf)) && ((!vr) || (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r7_original_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vc)) && (!((vc &&
      (!vf)) || (vr && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r7_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vc)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r7_probe2_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vc)) && ((vc && vr)
      && ((vf && (!vn)) && vd))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

-- Round 8. Test the goal ((c → (¬f ∧ ¬k)) ∧ (r → (¬n ∧ ¬d))).

theorem r8_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vc)) = true := by
  exact ⟨false, true, true, true, false, true, by decide⟩

theorem r8_conclusion_witness : ∃ vc vr vt vf vn vd vk : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vc)) && (!(((!vc) ||
      ((!vf) && (!vk))) && ((!vr) || ((!vn) && (!vd)))))) = true := by
  exact ⟨false, true, true, true, false, true, false, by decide⟩

theorem r8_original_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vc)) && (!((vc &&
      (!vf)) || (vr && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r8_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vc)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r8_probe2_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && vd && (!vn) && vt && (!vc)) && ((vc && vr)
      && ((vf && (!vn)) && vd))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

-- Round 9. Set the remote premise to ¬d.

theorem r9_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && (!vd) && (!vn) && vt && (!vc)) = true := by
  exact ⟨false, true, true, true, false, false, by decide⟩

theorem r9_conclusion_excluded (vc vr vt vf vn vd vk : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && (!vn) && vt && (!vc)) && (!(((!vc)
      || ((!vf) && (!vk))) && ((!vr) || ((!vn) && (!vd)))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd vk; decide +kernel)

theorem r9_original_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && (!vn) && vt && (!vc)) && (!((vc &&
      (!vf)) || (vr && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r9_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && (!vn) && vt && (!vc)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r9_probe2_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && (!vn) && vt && (!vc)) && ((vc &&
      vr) && ((vf && (!vn)) && vd))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

-- Round 10. Set the local premise to n.

theorem r10_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (!vc)) = true := by
  exact ⟨false, true, true, true, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ vc vr vt vf vn vd vk : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (!vc)) && (!(((!vc) ||
      ((!vf) && (!vk))) && ((!vr) || ((!vn) && (!vd)))))) = true := by
  exact ⟨false, true, true, true, true, false, false, by decide⟩

theorem r10_original_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (!vc)) && (!((vc &&
      (!vf)) || (vr && (!vn))))) = true := by
  exact ⟨false, true, true, true, true, false, by decide⟩

theorem r10_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (!vc)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r10_probe2_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (!vc)) && ((vc && vr)
      && ((vf && (!vn)) && vd))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

-- Round 11. Test the goal ((c → ¬f) ∧ (r → ¬n)).

theorem r11_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (!vc)) = true := by
  exact ⟨false, true, true, true, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (!vc)) && (!(((!vc) ||
      (!vf)) && ((!vr) || (!vn))))) = true := by
  exact ⟨false, true, true, true, true, false, by decide⟩

theorem r11_original_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (!vc)) && (!((vc &&
      (!vf)) || (vr && (!vn))))) = true := by
  exact ⟨false, true, true, true, true, false, by decide⟩

theorem r11_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (!vc)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r11_probe2_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (!vc)) && ((vc && vr)
      && ((vf && (!vn)) && vd))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

-- Round 12. Set the routes premise to (c ∧ r).

theorem r12_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (vc && vr)) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r12_conclusion_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (vc && vr)) &&
      (!(((!vc) || (!vf)) && ((!vr) || (!vn))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r12_original_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (vc && vr)) && (!((vc
      && (!vf)) || (vr && (!vn))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r12_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (vc && vr)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r12_probe2_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (vc && vr)) && ((vc &&
      vr) && ((vf && (!vn)) && vd))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

-- Round 13. Test the goal ((c ∧ ¬f) ∨ (r ∧ ¬n)).

theorem r13_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (vc && vr)) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r13_conclusion_witness : ∃ vc vr vt vf vn vd : Bool,
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (vc && vr)) && (!((vc
      && (!vf)) || (vr && (!vn))))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r13_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (vc && vr)) && ((vc &&
      (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r13_probe2_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && vf && (!vd) && vn && vt && (vc && vr)) && ((vc &&
      vr) && ((vf && (!vn)) && vd))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

-- Round 14. Set the miss premise to ¬f.

theorem r14_premises_witness : ∃ vc vr vt vf vn vd : Bool,
    ((vc || vr) && ((!vr) || vt) && (!vf) && (!vd) && vn && vt && (vc && vr)) = true := by
  exact ⟨true, true, true, false, true, false, by decide⟩

theorem r14_conclusion_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && (!vf) && (!vd) && vn && vt && (vc && vr)) &&
      (!((vc && (!vf)) || (vr && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r14_probe1_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && (!vf) && (!vd) && vn && vt && (vc && vr)) && ((vc
      && (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

theorem r14_probe2_excluded (vc vr vt vf vn vd : Bool) :
    (((vc || vr) && ((!vr) || vt) && (!vf) && (!vd) && vn && vt && (vc && vr)) && ((vc
      && vr) && ((vf && (!vn)) && vd))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn vd; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vc vr vf vn : Bool,
    (((vc && (!vf)) || (vr && (!vn)))) = true := by
  exact ⟨true, false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vc vr vt vf vn : Bool,
    (((vc && (!vr)) && (vt && (vf && (!vn))))) = true := by
  exact ⟨true, false, true, true, false, by decide⟩

theorem p2_for_p2_possible : ∃ vc vr vf vn vd : Bool,
    (((vc && vr) && ((vf && (!vn)) && vd))) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

theorem g_p1_for_p1_impossible (vc vr vt vf vn : Bool) :
    (((vc && (!vf)) || (vr && (!vn))) && ((vc && (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn; decide +kernel)

theorem g_p2_for_p2_possible : ∃ vc vr vf vn vd : Bool,
    (((vc && (!vf)) || (vr && (!vn))) && ((vc && vr) && ((vf && (!vn)) && vd))) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vc vr vt vf vn : Bool,
    (((vc && (!vr)) && (vt && (vf && (!vn))))) = true := by
  exact ⟨true, false, true, true, false, by decide⟩

theorem p1_p2_for_p2_possible : ∃ vc vr vf vn vd : Bool,
    (((vc && vr) && ((vf && (!vn)) && vd))) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vc vr vt vf vn : Bool) :
    (((vc && (!vf)) || (vr && (!vn))) && ((vc && (!vr)) && (vt && (vf && (!vn))))) = false := by
  first
  | grind
  | (revert vc vr vt vf vn; decide +kernel)

theorem g_p1_p2_for_p2_possible : ∃ vc vr vf vn vd : Bool,
    (((vc && (!vf)) || (vr && (!vn))) && ((vc && vr) && ((vf && (!vn)) && vd))) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

end Philosophy.Tests.Boolean.Gettier
