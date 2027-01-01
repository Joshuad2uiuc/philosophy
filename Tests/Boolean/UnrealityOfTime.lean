module

import Init

/-!
# McTaggart · The unreality of time

Can the first date act as a moving present?

Three ordered dates 0, 1 and 2 each have a clock reading. If neither the 0 indicator nor the 1
indicator lights, the display reads 2. A further bit permits an earlier assessment outside this
sample. No account of passage is encoded.

## Boolean variables

* `va` — clock at 0 shows 0
* `vb` — clock at 0 shows 1
* `vc` — clock at 1 shows 0
* `vd` — clock at 1 shows 1
* `ve` — clock at 2 shows 0
* `vf` — clock at 2 shows 1
* `vp` — an assessment precedes 0
* `vw` — event 0 was future at some earlier assessment

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* clock — `(¬(a ∧ b) ∧ ¬(c ∧ d)) ∧ ¬(e ∧ f)`
* endpoint — `¬p`
* index — `w ↔ p`
* first — `a ∧ (c ∧ e)`

Initial goal G — `a ∧ (d ∧ (¬e ∧ ¬f))`

* P1 (allow) — `(¬p ∧ a) ∧ (d ∧ (¬e ∧ ¬f))`
* P2 (forbid) — `¬p ∧ w`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.UnrealityOfTime

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && (va
      && (vc && ve))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      (va && (vc && ve))) && (!(va && (vd && ((!ve) && (!vf)))))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

theorem r0_probe1_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      (va && (vc && ve))) && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r0_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      (va && (vc && ve))) && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Round 1. Test the goal a ∧ ¬w.

theorem r1_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && (va
      && (vc && ve))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

theorem r1_conclusion_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      (va && (vc && ve))) && (!(va && (!vw)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r1_original_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      (va && (vc && ve))) && (!(va && (vd && ((!ve) && (!vf)))))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

theorem r1_probe1_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      (va && (vc && ve))) && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r1_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      (va && (vc && ve))) && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Round 2. Set the first premise to a.

theorem r2_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r2_conclusion_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      va) && (!(va && (!vw)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r2_original_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      va) && (!(va && (vd && ((!ve) && (!vf)))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      va) && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r2_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      va) && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Round 3. Test the goal d ∧ (¬e ∧ ¬f).

theorem r3_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      va) && (!(vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r3_original_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      va) && (!(va && (vd && ((!ve) && (!vf)))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      va) && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r3_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) &&
      va) && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Round 4. Set the monotone premise to ((¬a → ¬c) ∧ (¬c → ¬e)) ∧ ((¬(a ∨ b) → ¬(c ∨ d)) ∧ (¬(c
--   ∨ d) → ¬(e ∨ f))).

theorem r4_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf)))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf)))))) && (!(vd && ((!ve) &&
      (!vf))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r4_original_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf)))))) && (!(va && (vd && ((!ve) &&
      (!vf)))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r4_probe1_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf)))))) && (((!vp) && va) && (vd &&
      ((!ve) && (!vf))))) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r4_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf)))))) && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Round 5. Set the progress premise to ¬c.

theorem r5_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc)) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc)) && (!(vd && ((!ve)
      && (!vf))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r5_original_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc)) && (!(va && (vd &&
      ((!ve) && (!vf)))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r5_probe1_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc)) && (((!vp) && va) &&
      (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r5_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc)) && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Round 6. Set the final premise to ¬e ∧ ¬f.

theorem r6_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)))
      && (!(vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r6_original_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)))
      && (!(va && (vd && ((!ve) && (!vf)))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r6_probe1_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)))
      && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r6_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)))
      && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Round 7. Set the strict premise to c ∨ d.

theorem r7_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))
      && (vc || vd)) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r7_conclusion_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))
      && (vc || vd)) && (!(vd && ((!ve) && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r7_original_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))
      && (vc || vd)) && (!(va && (vd && ((!ve) && (!vf)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r7_probe1_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))
      && (vc || vd)) && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r7_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))
      && (vc || vd)) && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Round 8. Test the goal (d ∧ (¬e ∧ ¬f)) ∧ w.

theorem r8_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))
      && (vc || vd)) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))
      && (vc || vd)) && (!((vd && ((!ve) && (!vf))) && vw))) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r8_original_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))
      && (vc || vd)) && (!(va && (vd && ((!ve) && (!vf)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r8_probe1_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))
      && (vc || vd)) && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r8_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (!vp) && (vw == vp) && va
      && ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc
      || vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf))
      && (vc || vd)) && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Round 9. Remove the endpoint premise.

theorem r9_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (vw == vp) && va &&
      ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc ||
      vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)) &&
      (vc || vd)) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (vw == vp) && va &&
      ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc ||
      vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)) &&
      (vc || vd)) && (!((vd && ((!ve) && (!vf))) && vw))) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r9_original_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (vw == vp) && va &&
      ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc ||
      vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)) &&
      (vc || vd)) && (!(va && (vd && ((!ve) && (!vf)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r9_probe1_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (vw == vp) && va &&
      ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc ||
      vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)) &&
      (vc || vd)) && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, false, false, true, false, false, false, false, by decide⟩

theorem r9_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (vw == vp) && va &&
      ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc ||
      vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)) &&
      (vc || vd)) && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Round 10. Set the earlier premise to p.

theorem r10_premises_witness : ∃ va vb vc vd ve vf vp vw : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (vw == vp) && va &&
      ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc ||
      vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)) &&
      (vc || vd) && vp) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (vw == vp) && va &&
      ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc ||
      vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)) &&
      (vc || vd) && vp) && (!((vd && ((!ve) && (!vf))) && vw))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r10_original_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (vw == vp) && va &&
      ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc ||
      vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)) &&
      (vc || vd) && vp) && (!(va && (vd && ((!ve) && (!vf)))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r10_probe1_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (vw == vp) && va &&
      ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc ||
      vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)) &&
      (vc || vd) && vp) && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd ve vf vp vw : Bool) :
    (((((!(va && vb)) && (!(vc && vd))) && (!(ve && vf))) && (vw == vp) && va &&
      ((((!(!va)) || (!vc)) && ((!(!vc)) || (!ve))) && (((!(!(va || vb))) || (!(vc ||
      vd))) && ((!(!(vc || vd))) || (!(ve || vf))))) && (!vc) && ((!ve) && (!vf)) &&
      (vc || vd) && vp) && ((!vp) && vw)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vp vw; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vd ve vf : Bool,
    ((va && (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vd ve vf vp : Bool,
    ((((!vp) && va) && (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, true, false, false, false, by decide⟩

theorem p2_possible : ∃ vp vw : Bool,
    ((!((!vp) && vw))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vd ve vf vp : Bool,
    ((va && (vd && ((!ve) && (!vf)))) && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, true, false, false, false, by decide⟩

theorem g_p2_possible : ∃ va vd ve vf vp vw : Bool,
    ((va && (vd && ((!ve) && (!vf)))) && (!((!vp) && vw))) = true := by
  exact ⟨true, true, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vd ve vf vp vw : Bool,
    ((!((!vp) && vw)) && (((!vp) && va) && (vd && ((!ve) && (!vf))))) = true := by
  exact ⟨true, true, false, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vd ve vf vp vw : Bool,
    ((va && (vd && ((!ve) && (!vf)))) && (!((!vp) && vw)) && (((!vp) && va) && (vd &&
      ((!ve) && (!vf))))) = true := by
  exact ⟨true, true, false, false, false, false, by decide⟩

end Philosophy.Tests.Boolean.UnrealityOfTime
