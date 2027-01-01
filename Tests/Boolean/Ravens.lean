module

import Init

/-!
# Hempel · The ravens paradox

Can a locally confirming leaf select worse raven populations?

Four equiprobable scenes have one nonraven followed by one raven. The first two start with green
leaves and the last two with black stones. The second object determines universal truth. A row
specifies the four colors and a local verdict on the first leaf. The sample reveals the first
object only.

## Boolean variables

* `va` — scene one raven black
* `vb` — scene two raven black
* `vc` — scene three raven black
* `vd` — scene four raven black
* `vl` — leaf accepted as local instance
* `vp` — contrapositive treated as equivalent
* `vq` — positive instances admitted

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* policy — `p ∧ q`
* transfer — `(p ∧ q) → l`

Initial goal G — `l ∧ a`

* P1 (allow) — `(l ∧ ¬a) ∧ ((b ∧ c) ∧ d)`
* P2 (forbid) — `(p ∧ q) ∧ ¬l`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Ravens

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vl vp vq : Bool,
    ((vp && vq) && ((!(vp && vq)) || vl)) = true := by
  exact ⟨true, true, true, by decide⟩

theorem r0_conclusion_witness : ∃ va vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl)) && (!(vl && va))) = true := by
  exact ⟨false, true, true, true, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl)) && ((vl && (!va)) && ((vb && vc) && vd))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r0_probe2_excluded (vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl)) && ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert vl vp vq; decide +kernel)

-- Round 1. Test the goal l.

theorem r1_premises_witness : ∃ vl vp vq : Bool,
    ((vp && vq) && ((!(vp && vq)) || vl)) = true := by
  exact ⟨true, true, true, by decide⟩

theorem r1_conclusion_excluded (vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl)) && (!vl)) = false := by
  first
  | grind
  | (revert vl vp vq; decide +kernel)

theorem r1_original_witness : ∃ va vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl)) && (!(vl && va))) = true := by
  exact ⟨false, true, true, true, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl)) && ((vl && (!va)) && ((vb && vc) && vd))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r1_probe2_excluded (vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl)) && ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert vl vp vq; decide +kernel)

-- Round 2. Test the goal ((a ∧ b) ∧ ¬(c ∧ d)) ∨ ((a ∨ b) ∧ ¬(c ∨ d)).

theorem r2_premises_witness : ∃ vl vp vq : Bool,
    ((vp && vq) && ((!(vp && vq)) || vl)) = true := by
  exact ⟨true, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl)) && (!(((va && vb) && (!(vc && vd))) || ((va
      || vb) && (!(vc || vd)))))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r2_original_witness : ∃ va vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl)) && (!(vl && va))) = true := by
  exact ⟨false, true, true, true, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl)) && ((vl && (!va)) && ((vb && vc) && vd))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r2_probe2_excluded (vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl)) && ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert vl vp vq; decide +kernel)

-- Round 3. Set the diversity premise to (a ∨ b) ∧ ¬(a ∧ b).

theorem r3_premises_witness : ∃ va vb vl vp vq : Bool,
    ((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb)))) = true := by
  exact ⟨true, false, true, true, true, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb)))) && (!(((va
      && vb) && (!(vc && vd))) || ((va || vb) && (!(vc || vd)))))) = true := by
  exact ⟨true, false, true, false, true, true, true, by decide⟩

theorem r3_original_witness : ∃ va vb vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb)))) && (!(vl
      && va))) = true := by
  exact ⟨false, true, true, true, true, by decide⟩

theorem r3_probe1_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb)))) && ((vl &&
      (!va)) && ((vb && vc) && vd))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r3_probe2_excluded (va vb vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb)))) && ((vp &&
      vq) && (!vl))) = false := by
  first
  | grind
  | (revert va vb vl vp vq; decide +kernel)

-- Round 4. Set the comparison premise to ¬(c ∧ d).

theorem r4_premises_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc &&
      vd))) = true := by
  exact ⟨true, false, false, false, true, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc &&
      vd))) && (!(((va && vb) && (!(vc && vd))) || ((va || vb) && (!(vc || vd)))))) = true := by
  exact ⟨true, false, true, false, true, true, true, by decide⟩

theorem r4_original_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc &&
      vd))) && (!(vl && va))) = true := by
  exact ⟨false, true, false, false, true, true, true, by decide⟩

theorem r4_probe1_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc &&
      vd))) && ((vl && (!va)) && ((vb && vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

theorem r4_probe2_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc &&
      vd))) && ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

-- Round 5. Test the goal ¬(c ∧ d) ∧ l.

theorem r5_premises_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc &&
      vd))) = true := by
  exact ⟨true, false, false, false, true, true, true, by decide⟩

theorem r5_conclusion_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc &&
      vd))) && (!((!(vc && vd)) && vl))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

theorem r5_original_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc &&
      vd))) && (!(vl && va))) = true := by
  exact ⟨false, true, false, false, true, true, true, by decide⟩

theorem r5_probe1_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc &&
      vd))) && ((vl && (!va)) && ((vb && vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

theorem r5_probe2_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc &&
      vd))) && ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

-- Round 6. Set the comparison premise to ¬(c ∨ d).

theorem r6_premises_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc ||
      vd))) = true := by
  exact ⟨true, false, false, false, true, true, true, by decide⟩

theorem r6_conclusion_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc ||
      vd))) && (!((!(vc && vd)) && vl))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

theorem r6_original_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc ||
      vd))) && (!(vl && va))) = true := by
  exact ⟨false, true, false, false, true, true, true, by decide⟩

theorem r6_probe1_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc ||
      vd))) && ((vl && (!va)) && ((vb && vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

theorem r6_probe2_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc ||
      vd))) && ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

-- Round 7. Test the goal ((a ∧ b) ∧ ¬(c ∧ d)) ∨ ((a ∨ b) ∧ ¬(c ∨ d)).

theorem r7_premises_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc ||
      vd))) = true := by
  exact ⟨true, false, false, false, true, true, true, by decide⟩

theorem r7_conclusion_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc ||
      vd))) && (!(((va && vb) && (!(vc && vd))) || ((va || vb) && (!(vc || vd)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

theorem r7_original_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc ||
      vd))) && (!(vl && va))) = true := by
  exact ⟨false, true, false, false, true, true, true, by decide⟩

theorem r7_probe1_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc ||
      vd))) && ((vl && (!va)) && ((vb && vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (!(vc ||
      vd))) && ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

-- Round 8. Set the comparison premise to c ∧ d.

theorem r8_premises_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc &&
      vd)) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc &&
      vd)) && (!(((va && vb) && (!(vc && vd))) || ((va || vb) && (!(vc || vd)))))) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r8_original_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc &&
      vd)) && (!(vl && va))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r8_probe1_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc &&
      vd)) && ((vl && (!va)) && ((vb && vc) && vd))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r8_probe2_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc &&
      vd)) && ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

-- Round 9. Test the goal l ∧ (((c ∧ d) ∧ ¬(a ∧ b)) ∨ ((c ∨ d) ∧ ¬(a ∨ b))).

theorem r9_premises_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc &&
      vd)) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r9_conclusion_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc &&
      vd)) && (!(vl && (((vc && vd) && (!(va && vb))) || ((vc || vd) && (!(va ||
      vb))))))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

theorem r9_original_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc &&
      vd)) && (!(vl && va))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r9_probe1_witness : ∃ va vb vc vd vl vp vq : Bool,
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc &&
      vd)) && ((vl && (!va)) && ((vb && vc) && vd))) = true := by
  exact ⟨false, true, true, true, true, true, true, by decide⟩

theorem r9_probe2_excluded (va vb vc vd vl vp vq : Bool) :
    (((vp && vq) && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc &&
      vd)) && ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

-- Round 10. Set the policy premise to q.

theorem r10_premises_witness : ∃ va vb vc vd vl vp vq : Bool,
    (vq && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc && vd)) = true := by
  exact ⟨true, false, true, true, false, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vq && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc && vd)) &&
      (!(vl && (((vc && vd) && (!(va && vb))) || ((vc || vd) && (!(va || vb))))))) = true := by
  exact ⟨true, false, true, true, false, false, true, by decide⟩

theorem r10_original_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vq && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc && vd)) &&
      (!(vl && va))) = true := by
  exact ⟨true, false, true, true, false, false, true, by decide⟩

theorem r10_probe1_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vq && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc && vd)) &&
      ((vl && (!va)) && ((vb && vc) && vd))) = true := by
  exact ⟨false, true, true, true, true, false, true, by decide⟩

theorem r10_probe2_excluded (va vb vc vd vl vp vq : Bool) :
    ((vq && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc && vd)) &&
      ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

-- Round 11. Test the goal ((c ∧ d) ∧ ¬(a ∧ b)) ∨ ((c ∨ d) ∧ ¬(a ∨ b)).

theorem r11_premises_witness : ∃ va vb vc vd vl vp vq : Bool,
    (vq && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc && vd)) = true := by
  exact ⟨true, false, true, true, false, false, true, by decide⟩

theorem r11_conclusion_excluded (va vb vc vd vl vp vq : Bool) :
    ((vq && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc && vd)) &&
      (!(((vc && vd) && (!(va && vb))) || ((vc || vd) && (!(va || vb)))))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

theorem r11_original_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vq && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc && vd)) &&
      (!(vl && va))) = true := by
  exact ⟨true, false, true, true, false, false, true, by decide⟩

theorem r11_probe1_witness : ∃ va vb vc vd vl vp vq : Bool,
    ((vq && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc && vd)) &&
      ((vl && (!va)) && ((vb && vc) && vd))) = true := by
  exact ⟨false, true, true, true, true, false, true, by decide⟩

theorem r11_probe2_excluded (va vb vc vd vl vp vq : Bool) :
    ((vq && ((!(vp && vq)) || vl) && ((va || vb) && (!(va && vb))) && (vc && vd)) &&
      ((vp && vq) && (!vl))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vl : Bool,
    ((vl && va)) = true := by
  exact ⟨true, true, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd vl : Bool,
    (((vl && (!va)) && ((vb && vc) && vd))) = true := by
  exact ⟨false, true, true, true, true, by decide⟩

theorem p2_possible : ∃ vl vp vq : Bool,
    ((!((vp && vq) && (!vl)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vc vd vl : Bool) :
    ((vl && va) && ((vl && (!va)) && ((vb && vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vl; decide +kernel)

theorem g_p2_possible : ∃ va vl vp vq : Bool,
    ((vl && va) && (!((vp && vq) && (!vl)))) = true := by
  exact ⟨true, true, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd vl vp vq : Bool,
    ((!((vp && vq) && (!vl))) && ((vl && (!va)) && ((vb && vc) && vd))) = true := by
  exact ⟨false, true, true, true, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vc vd vl vp vq : Bool) :
    ((vl && va) && (!((vp && vq) && (!vl))) && ((vl && (!va)) && ((vb && vc) && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd vl vp vq; decide +kernel)

end Philosophy.Tests.Boolean.Ravens
