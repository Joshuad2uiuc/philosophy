module

import Init

/-!
# Arrow · Social choice and impossibility

Can a single exception on flat ballots protect all shared ties?

Two voters. F has wholly flat ballots. At Z both rank z above x tied with y. At S the first ties
x with y and the second favors x. Compare only x against y and test three social comparisons,
without classifying full rules.

## Boolean variables

* `va` — society favors x at F
* `vb` — society favors y at F
* `vc` — society favors x at Z
* `vd` — society favors y at Z
* `ve` — society favors x at S
* `vf` — society favors y at S
* `vr` — default strictly ranks x over y rather than y over x
* `vt` — exception suspends default at F

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* comparisons — `((¬((a ∧ b)) ∧ ¬(c ∧ d)) ∧ ¬(e ∧ f))`
* fallback — `((c ↔ r) ∧ (d ↔ ¬r))`
* flat — `((a ↔ (r ∧ ¬t)) ∧ (b ↔ (¬r ∧ ¬t)))`
* unopposed — `e`

Initial goal G — `((¬a ∧ ¬b) ∧ (¬c ∧ ¬d))`

* P1 (allow) — `(((¬a ∧ ¬b) ∧ (¬c ∧ ¬d)) ∧ e)`
* P2 (forbid) — `((¬a ∧ ¬b) ∧ d)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.SocialChoice

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve) = true := by
  exact ⟨false, true, false, true, true, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve) &&
      (!(((!va) && (!vb)) && ((!vc) && (!vd))))) = true := by
  exact ⟨false, true, false, true, true, false, false, false, by decide⟩

theorem r0_probe1_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve) &&
      ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r0_probe2_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve) && (((!va)
      && (!vb)) && vd)) = true := by
  exact ⟨false, false, false, true, true, false, false, true, by decide⟩

-- Round 1. Set the order premise to r.

theorem r1_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr) &&
      (!(((!va) && (!vb)) && ((!vc) && (!vd))))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r1_probe1_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr) &&
      ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r1_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr) &&
      (((!va) && (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Round 2. Set the exception premise to t.

theorem r2_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) = true := by
  exact ⟨false, false, true, false, true, false, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && (!(((!va) && (!vb)) && ((!vc) && (!vd))))) = true := by
  exact ⟨false, false, true, false, true, false, true, true, by decide⟩

theorem r2_probe1_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r2_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && (((!va) && (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Round 3. Test the goal (¬a ∧ ¬b).

theorem r3_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) = true := by
  exact ⟨false, false, true, false, true, false, true, true, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r3_original_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && (!(((!va) && (!vb)) && ((!vc) && (!vd))))) = true := by
  exact ⟨false, false, true, false, true, false, true, true, by decide⟩

theorem r3_probe1_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r3_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && (((!va) && (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Round 4. Test the goal ((a ↔ c) ∧ (b ↔ d)).

theorem r4_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) = true := by
  exact ⟨false, false, true, false, true, false, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && (!((va == vc) && (vb == vd)))) = true := by
  exact ⟨false, false, true, false, true, false, true, true, by decide⟩

theorem r4_original_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && (!(((!va) && (!vb)) && ((!vc) && (!vd))))) = true := by
  exact ⟨false, false, true, false, true, false, true, true, by decide⟩

theorem r4_probe1_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r4_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      vt) && (((!va) && (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Round 5. Set the exception premise to ¬t.

theorem r5_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      (!vt)) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r5_conclusion_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      (!vt)) && (!((va == vc) && (vb == vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r5_original_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      (!vt)) && (!(((!va) && (!vb)) && ((!vc) && (!vd))))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r5_probe1_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      (!vt)) && ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r5_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      (!vt)) && (((!va) && (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Round 6. Test the goal ((¬a ∧ ¬b) ∧ (¬c ∧ ¬d)).

theorem r6_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      (!vt)) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      (!vt)) && (!(((!va) && (!vb)) && ((!vc) && (!vd))))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r6_probe1_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      (!vt)) && ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r6_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((vc == vr) && (vd ==
      (!vr))) && ((va == (vr && (!vt))) && (vb == ((!vr) && (!vt)))) && ve && vr &&
      (!vt)) && (((!va) && (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Round 7. Remove the fallback premise.

theorem r7_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && (!vt)) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && (!vt)) && (!(((!va) && (!vb)) && ((!vc)
      && (!vd))))) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r7_probe1_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && (!vt)) && ((((!va) && (!vb)) && ((!vc)
      && (!vd))) && ve)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && (!vt)) && (((!va) && (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Round 8. Set the exception premise to t.

theorem r8_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt) && (!(((!va) && (!vb)) && ((!vc) &&
      (!vd))))) = true := by
  exact ⟨false, false, true, false, true, false, true, true, by decide⟩

theorem r8_probe1_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt) && ((((!va) && (!vb)) && ((!vc) &&
      (!vd))) && ve)) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r8_probe2_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt) && (((!va) && (!vb)) && vd)) = true := by
  exact ⟨false, false, false, true, true, false, true, true, by decide⟩

-- Round 9. Set the independence premise to (a ↔ c).

theorem r9_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc)) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc)) && (!(((!va) &&
      (!vb)) && ((!vc) && (!vd))))) = true := by
  exact ⟨false, false, false, true, true, false, true, true, by decide⟩

theorem r9_probe1_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc)) && ((((!va) && (!vb))
      && ((!vc) && (!vd))) && ve)) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r9_probe2_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc)) && (((!va) && (!vb))
      && vd)) = true := by
  exact ⟨false, false, false, true, true, false, true, true, by decide⟩

-- Round 10. Set the reverse premise to (b ↔ d).

theorem r10_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc) && (vb == vd)) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc) && (vb == vd)) &&
      (!(((!va) && (!vb)) && ((!vc) && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r10_probe1_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc) && (vb == vd)) &&
      ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r10_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc) && (vb == vd)) &&
      (((!va) && (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Round 11. Test the goal ((¬c ∧ ¬d) ∧ e).

theorem r11_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc) && (vb == vd)) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r11_conclusion_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc) && (vb == vd)) &&
      (!(((!vc) && (!vd)) && ve))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r11_original_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc) && (vb == vd)) &&
      (!(((!va) && (!vb)) && ((!vc) && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r11_probe1_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc) && (vb == vd)) &&
      ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r11_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && ve && vr && vt && (va == vc) && (vb == vd)) &&
      (((!va) && (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Round 12. Remove the unopposed premise.

theorem r12_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && vr && vt && (va == vc) && (vb == vd)) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && vr && vt && (va == vc) && (vb == vd)) && (!(((!vc)
      && (!vd)) && ve))) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r12_original_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && vr && vt && (va == vc) && (vb == vd)) && (!(((!va)
      && (!vb)) && ((!vc) && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r12_probe1_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && vr && vt && (va == vc) && (vb == vd)) && ((((!va)
      && (!vb)) && ((!vc) && (!vd))) && ve)) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r12_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && vr && vt && (va == vc) && (vb == vd)) && (((!va) &&
      (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Round 13. Set the directed premise to (f ↔ b).

theorem r13_premises_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && vr && vt && (va == vc) && (vb == vd) && (vf == vb)) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r13_conclusion_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && vr && vt && (va == vc) && (vb == vd) && (vf == vb))
      && (!(((!vc) && (!vd)) && ve))) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r13_original_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && vr && vt && (va == vc) && (vb == vd) && (vf == vb))
      && (!(((!va) && (!vb)) && ((!vc) && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

theorem r13_probe1_witness : ∃ va vb vc vd ve vf vr vt : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && vr && vt && (va == vc) && (vb == vd) && (vf == vb))
      && ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = true := by
  exact ⟨false, false, false, false, true, false, true, true, by decide⟩

theorem r13_probe2_excluded (va vb vc vd ve vf vr vt : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && ((va == (vr && (!vt))) &&
      (vb == ((!vr) && (!vt)))) && vr && vt && (va == vc) && (vb == vd) && (vf == vb))
      && (((!va) && (!vb)) && vd)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vr vt; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb vc vd : Bool,
    ((((!va) && (!vb)) && ((!vc) && (!vd)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd ve : Bool,
    (((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem p2_possible : ∃ va vb vd : Bool,
    ((!(((!va) && (!vb)) && vd))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vd ve : Bool,
    ((((!va) && (!vb)) && ((!vc) && (!vd))) && ((((!va) && (!vb)) && ((!vc) && (!vd)))
      && ve)) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem g_p2_possible : ∃ va vb vc vd : Bool,
    ((((!va) && (!vb)) && ((!vc) && (!vd))) && (!(((!va) && (!vb)) && vd))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd ve : Bool,
    ((!(((!va) && (!vb)) && vd)) && ((((!va) && (!vb)) && ((!vc) && (!vd))) && ve)) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vd ve : Bool,
    ((((!va) && (!vb)) && ((!vc) && (!vd))) && (!(((!va) && (!vb)) && vd)) && ((((!va)
      && (!vb)) && ((!vc) && (!vd))) && ve)) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

end Philosophy.Tests.Boolean.SocialChoice
