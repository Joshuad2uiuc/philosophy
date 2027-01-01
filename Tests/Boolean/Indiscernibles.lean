module

import Init

/-!
# Leibniz and Black · Identity of indiscernibles

Can positive distance replace an exact diagonal test?

Compare neighboring or opposite square positions, plus a coincident control. The edge predicate
is always available. The recorded binary test is the union of distance tests actually consulted.
Symmetry of primitive descriptions is supplied separately.

## Boolean variables

* `vd` — centers separated
* `ve` — one edge length apart
* `vk` — exact diagonal predicate available
* `vp` — positive distance predicate available
* `vr` — the binary test relates the pair
* `vs` — the test admits a self-pair
* `vu` — unary descriptions agree
* `vv` — a symmetry preserves all primitives and carries the first position to the second

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* geometry — `(e → d)`
* test — `(r ↔ e)`
* exact — `(¬k ∧ ¬p)`
* self — `¬s`
* transport — `(v → u)`
* rotation — `v`

Initial goal G — `(d → (r ∧ ¬s))`

* P1 (allow) — `d ∧ ¬e ∧ ¬k ∧ p ∧ r ∧ ¬s ∧ u`
* P2 (forbid) — `¬d ∧ ¬e ∧ r ∧ ¬s`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Indiscernibles

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((!ve) || vd) && (vr == ve) && ((!vk) && (!vp)) && (!vs) && ((!vv) || vu) && vv) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r0_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == ve) && ((!vk) && (!vp)) && (!vs) && ((!vv) || vu) && vv)
      && (!((!vd) || (vr && (!vs))))) = true := by
  exact ⟨true, false, false, false, false, false, true, true, by decide⟩

theorem r0_probe1_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == ve) && ((!vk) && (!vp)) && (!vs) && ((!vv) || vu) && vv)
      && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r0_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == ve) && ((!vk) && (!vp)) && (!vs) && ((!vv) || vu) && vv)
      && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 1. Set the geometry premise to (d ∧ ¬e).

theorem r1_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((vd && (!ve)) && (vr == ve) && ((!vk) && (!vp)) && (!vs) && ((!vv) || vu) && vv) = true := by
  exact ⟨true, false, false, false, false, false, true, true, by decide⟩

theorem r1_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == ve) && ((!vk) && (!vp)) && (!vs) && ((!vv) || vu) && vv)
      && (!((!vd) || (vr && (!vs))))) = true := by
  exact ⟨true, false, false, false, false, false, true, true, by decide⟩

theorem r1_probe1_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == ve) && ((!vk) && (!vp)) && (!vs) && ((!vv) || vu) && vv)
      && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r1_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == ve) && ((!vk) && (!vp)) && (!vs) && ((!vv) || vu) && vv)
      && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 2. Set the exact premise to (k ∧ ¬p).

theorem r2_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((vd && (!ve)) && (vr == ve) && (vk && (!vp)) && (!vs) && ((!vv) || vu) && vv) = true := by
  exact ⟨true, false, true, false, false, false, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == ve) && (vk && (!vp)) && (!vs) && ((!vv) || vu) && vv) &&
      (!((!vd) || (vr && (!vs))))) = true := by
  exact ⟨true, false, true, false, false, false, true, true, by decide⟩

theorem r2_probe1_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == ve) && (vk && (!vp)) && (!vs) && ((!vv) || vu) && vv) &&
      ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r2_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == ve) && (vk && (!vp)) && (!vs) && ((!vv) || vu) && vv) &&
      ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 3. Set the test premise to (r ↔ (e ∨ (d ∧ k))).

theorem r3_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((vd && (!ve)) && (vr == (ve || (vd && vk))) && (vk && (!vp)) && (!vs) && ((!vv)
      || vu) && vv) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r3_conclusion_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && (vk && (!vp)) && (!vs) && ((!vv)
      || vu) && vv) && (!((!vd) || (vr && (!vs))))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r3_probe1_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && (vk && (!vp)) && (!vs) && ((!vv)
      || vu) && vv) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r3_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && (vk && (!vp)) && (!vs) && ((!vv)
      || vu) && vv) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 4. Test the goal ((r ∧ ¬s) ∧ ¬u).

theorem r4_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((vd && (!ve)) && (vr == (ve || (vd && vk))) && (vk && (!vp)) && (!vs) && ((!vv)
      || vu) && vv) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && (vk && (!vp)) && (!vs) && ((!vv)
      || vu) && vv) && (!((vr && (!vs)) && (!vu)))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r4_original_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && (vk && (!vp)) && (!vs) && ((!vv)
      || vu) && vv) && (!((!vd) || (vr && (!vs))))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r4_probe1_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && (vk && (!vp)) && (!vs) && ((!vv)
      || vu) && vv) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r4_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && (vk && (!vp)) && (!vs) && ((!vv)
      || vu) && vv) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 5. Set the exact premise to (¬k ∧ p).

theorem r5_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((vd && (!ve)) && (vr == (ve || (vd && vk))) && ((!vk) && vp) && (!vs) && ((!vv)
      || vu) && vv) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r5_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && ((!vk) && vp) && (!vs) && ((!vv)
      || vu) && vv) && (!((vr && (!vs)) && (!vu)))) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r5_original_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && ((!vk) && vp) && (!vs) && ((!vv)
      || vu) && vv) && (!((!vd) || (vr && (!vs))))) = true := by
  exact ⟨true, false, false, true, false, false, true, true, by decide⟩

theorem r5_probe1_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && ((!vk) && vp) && (!vs) && ((!vv)
      || vu) && vv) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r5_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && vk))) && ((!vk) && vp) && (!vs) && ((!vv)
      || vu) && vv) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 6. Set the test premise to (r ↔ (e ∨ (d ∧ (k ∨ p)))).

theorem r6_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && (!vs) &&
      ((!vv) || vu) && vv) = true := by
  exact ⟨true, false, false, true, true, false, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && (!vs) &&
      ((!vv) || vu) && vv) && (!((vr && (!vs)) && (!vu)))) = true := by
  exact ⟨true, false, false, true, true, false, true, true, by decide⟩

theorem r6_original_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && (!vs) &&
      ((!vv) || vu) && vv) && (!((!vd) || (vr && (!vs))))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r6_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && (!vs) &&
      ((!vv) || vu) && vv) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) &&
      vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, true, by decide⟩

theorem r6_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && (!vs) &&
      ((!vv) || vu) && vv) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 7. Test the goal ((r ∧ ¬s) ∧ u).

theorem r7_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && (!vs) &&
      ((!vv) || vu) && vv) = true := by
  exact ⟨true, false, false, true, true, false, true, true, by decide⟩

theorem r7_conclusion_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && (!vs) &&
      ((!vv) || vu) && vv) && (!((vr && (!vs)) && vu))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r7_original_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && (!vs) &&
      ((!vv) || vu) && vv) && (!((!vd) || (vr && (!vs))))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r7_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && (!vs) &&
      ((!vv) || vu) && vv) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) &&
      vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, true, by decide⟩

theorem r7_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && (!vs) &&
      ((!vv) || vu) && vv) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 8. Remove the self premise.

theorem r8_premises_witness : ∃ vd ve vk vp vr vu vv : Bool,
    ((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv) ||
      vu) && vv) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && vv) && (!((vr && (!vs)) && vu))) = true := by
  exact ⟨true, false, false, true, true, true, true, true, by decide⟩

theorem r8_original_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && vv) && (!((!vd) || (vr && (!vs))))) = true := by
  exact ⟨true, false, false, true, true, true, true, true, by decide⟩

theorem r8_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && vv) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, true, by decide⟩

theorem r8_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && vv) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 9. Remove the rotation premise.

theorem r9_premises_witness : ∃ vd ve vk vp vr vu vv : Bool,
    ((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv) ||
      vu)) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu)) && (!((vr && (!vs)) && vu))) = true := by
  exact ⟨true, false, false, true, true, false, false, false, by decide⟩

theorem r9_original_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu)) && (!((!vd) || (vr && (!vs))))) = true := by
  exact ⟨true, false, false, true, true, true, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu)) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, false, by decide⟩

theorem r9_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu)) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 10. Set the self premise to (s → ¬p).

theorem r10_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv) ||
      vu) && ((!vs) || (!vp))) = true := by
  exact ⟨true, false, false, true, true, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && (!((vr && (!vs)) && vu))) = true := by
  exact ⟨true, false, false, true, true, false, false, false, by decide⟩

theorem r10_original_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && (!((!vd) || (vr && (!vs))))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r10_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) &&
      (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, false, by decide⟩

theorem r10_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    (((vd && (!ve)) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 11. Set the geometry premise to (e → d).

theorem r11_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv) ||
      vu) && ((!vs) || (!vp))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && (!((vr && (!vs)) && vu))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r11_original_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && (!((!vd) || (vr && (!vs))))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r11_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) &&
      (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, false, by decide⟩

theorem r11_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 12. Test the goal ((v → u) ∧ (d ↔ (r ∧ ¬s))).

theorem r12_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv) ||
      vu) && ((!vs) || (!vp))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r12_conclusion_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && (!(((!vv) || vu) && (vd == (vr && (!vs)))))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r12_original_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && (!((!vd) || (vr && (!vs))))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r12_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) &&
      (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, false, by decide⟩

theorem r12_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vk) && vp) && ((!vv)
      || vu) && ((!vs) || (!vp))) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 13. Remove the exact premise.

theorem r13_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && ((!vs) ||
      (!vp))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r13_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && ((!vs)
      || (!vp))) && (!(((!vv) || vu) && (vd == (vr && (!vs)))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r13_original_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && ((!vs)
      || (!vp))) && (!((!vd) || (vr && (!vs))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r13_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && ((!vs)
      || (!vp))) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, false, by decide⟩

theorem r13_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && ((!vs)
      || (!vp))) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 14. Set the self premise to ¬s.

theorem r14_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r14_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs))
      && (!(((!vv) || vu) && (vd == (vr && (!vs)))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r14_original_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs))
      && (!((!vd) || (vr && (!vs))))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem r14_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs))
      && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, false, by decide⟩

theorem r14_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs))
      && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 15. Set the rotation premise to v.

theorem r15_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs) &&
      vv) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r15_conclusion_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs) &&
      vv) && (!(((!vv) || vu) && (vd == (vr && (!vs)))))) = true := by
  exact ⟨true, false, false, false, false, false, true, true, by decide⟩

theorem r15_original_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs) &&
      vv) && (!((!vd) || (vr && (!vs))))) = true := by
  exact ⟨true, false, false, false, false, false, true, true, by decide⟩

theorem r15_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs) &&
      vv) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, true, by decide⟩

theorem r15_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs) &&
      vv) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Round 16. Test the goal (u ∧ ((d ∧ (e ∨ (k ∨ p))) ↔ (r ∧ ¬s))).

theorem r16_premises_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    (((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs) &&
      vv) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r16_conclusion_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs) &&
      vv) && (!(vu && ((vd && (ve || (vk || vp))) == (vr && (!vs)))))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

theorem r16_original_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs) &&
      vv) && (!((!vd) || (vr && (!vs))))) = true := by
  exact ⟨true, false, false, false, false, false, true, true, by decide⟩

theorem r16_probe1_witness : ∃ vd ve vk vp vr vs vu vv : Bool,
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs) &&
      vv) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, true, by decide⟩

theorem r16_probe2_excluded (vd ve vk vp vr vs vu vv : Bool) :
    ((((!ve) || vd) && (vr == (ve || (vd && (vk || vp)))) && ((!vv) || vu) && (!vs) &&
      vv) && ((((!vd) && (!ve)) && vr) && (!vs))) = false := by
  first
  | grind
  | (revert vd ve vk vp vr vs vu vv; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vd vr vs : Bool,
    (((!vd) || (vr && (!vs)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vd ve vk vp vr vs vu : Bool,
    (((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, by decide⟩

theorem p2_possible : ∃ vd ve vr vs : Bool,
    ((!((((!vd) && (!ve)) && vr) && (!vs)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vd ve vk vp vr vs vu : Bool,
    (((!vd) || (vr && (!vs))) && ((((((vd && (!ve)) && (!vk)) && vp) && vr) && (!vs))
      && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, by decide⟩

theorem g_p2_possible : ∃ vd ve vr vs : Bool,
    (((!vd) || (vr && (!vs))) && (!((((!vd) && (!ve)) && vr) && (!vs)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vd ve vk vp vr vs vu : Bool,
    ((!((((!vd) && (!ve)) && vr) && (!vs))) && ((((((vd && (!ve)) && (!vk)) && vp) &&
      vr) && (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vd ve vk vp vr vs vu : Bool,
    (((!vd) || (vr && (!vs))) && (!((((!vd) && (!ve)) && vr) && (!vs))) && ((((((vd &&
      (!ve)) && (!vk)) && vp) && vr) && (!vs)) && vu)) = true := by
  exact ⟨true, false, false, true, true, false, true, by decide⟩

end Philosophy.Tests.Boolean.Indiscernibles
