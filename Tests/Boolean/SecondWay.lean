module

import Init

/-!
# Aquinas · The Second Way

Can cutting a relay locate an origin?

A lamp is fed through a relay. Compare a live observation and cutting the left line with both
upstream feeds held fixed. The right line is a required second input or a substitute. No row
enumerates a regress.

## Boolean variables

* `vl` — lamp lit before cut
* `vr` — relay powered before cut
* `va` — left lead live before cut
* `vb` — right lead live
* `vc` — lamp lit after cut
* `vd` — relay powered after cut
* `vp` — left feed wired for upstream input
* `vq` — right feed wired for upstream input
* `vt` — trace of left lead reaches a generator with no input
* `vx` — left lead live after cut

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* observation — `l`
* lamp — `(l ↔ r) ∧ (c ↔ d)`
* supply — `r ↔ (a ∧ b)`
* cut — `d ↔ (x ∧ b)`
* break — `¬x`

Initial goal G — `¬c`

* P1 (allow) — `(a ∧ ¬b) ∧ ((¬c ∧ p) ∧ ¬t)`
* P2 (forbid) — `(¬b ∧ ¬x) ∧ c`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.SecondWay

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vl vr va vb vc vd vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va && vb)) && (vd == (vx && vb)) &&
      (!vx)) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r0_conclusion_excluded (vl vr va vb vc vd vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va && vb)) && (vd == (vx && vb)) &&
      (!vx)) && (!(!vc))) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vx; decide +kernel)

theorem r0_probe1_excluded (vl vr va vb vc vd vp vt vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va && vb)) && (vd == (vx && vb)) &&
      (!vx)) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vt vx; decide +kernel)

theorem r0_probe2_excluded (vl vr va vb vc vd vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va && vb)) && (vd == (vx && vb)) &&
      (!vx)) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vx; decide +kernel)

-- Round 1. Set the cut premise to d ↔ (x ∨ b).

theorem r1_premises_witness : ∃ vl vr va vb vc vd vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va && vb)) && (vd == (vx || vb)) &&
      (!vx)) = true := by
  exact ⟨true, true, true, true, true, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ vl vr va vb vc vd vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va && vb)) && (vd == (vx || vb)) &&
      (!vx)) && (!(!vc))) = true := by
  exact ⟨true, true, true, true, true, true, false, by decide⟩

theorem r1_probe1_excluded (vl vr va vb vc vd vp vt vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va && vb)) && (vd == (vx || vb)) &&
      (!vx)) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vt vx; decide +kernel)

theorem r1_probe2_excluded (vl vr va vb vc vd vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va && vb)) && (vd == (vx || vb)) &&
      (!vx)) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vx; decide +kernel)

-- Round 2. Set the supply premise to r ↔ (a ∨ b).

theorem r2_premises_witness : ∃ vl vr va vb vc vd vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx)) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vl vr va vb vc vd vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx)) && (!(!vc))) = true := by
  exact ⟨true, true, false, true, true, true, false, by decide⟩

theorem r2_probe1_witness : ∃ vl vr va vb vc vd vp vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx)) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r2_probe2_excluded (vl vr va vb vc vd vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx)) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vx; decide +kernel)

-- Round 3. Set the use premise to a.

theorem r3_premises_witness : ∃ vl vr va vb vc vd vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vl vr va vb vc vd vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va) && (!(!vc))) = true := by
  exact ⟨true, true, true, true, true, true, false, by decide⟩

theorem r3_probe1_witness : ∃ vl vr va vb vc vd vp vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r3_probe2_excluded (vl vr va vb vc vd vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vx; decide +kernel)

-- Round 4. Set the isolation premise to ¬b.

theorem r4_premises_witness : ∃ vl vr va vb vc vd vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb)) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r4_conclusion_excluded (vl vr va vb vc vd vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb)) && (!(!vc))) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vx; decide +kernel)

theorem r4_probe1_witness : ∃ vl vr va vb vc vd vp vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb)) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r4_probe2_excluded (vl vr va vb vc vd vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb)) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vx; decide +kernel)

-- Round 5. Test the goal (¬c ∧ ¬p).

theorem r5_premises_witness : ∃ vl vr va vb vc vd vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb)) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vl vr va vb vc vd vp vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb)) && (!((!vc) && (!vp)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r5_original_excluded (vl vr va vb vc vd vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb)) && (!(!vc))) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vx; decide +kernel)

theorem r5_probe1_witness : ∃ vl vr va vb vc vd vp vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb)) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r5_probe2_excluded (vl vr va vb vc vd vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb)) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vx; decide +kernel)

-- Round 6. Set the trace premise to p.

theorem r6_premises_witness : ∃ vl vr va vb vc vd vp vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r6_conclusion_witness : ∃ vl vr va vb vc vd vp vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp) && (!((!vc) && (!vp)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r6_original_excluded (vl vr va vb vc vd vp vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp) && (!(!vc))) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vx; decide +kernel)

theorem r6_probe1_witness : ∃ vl vr va vb vc vd vp vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r6_probe2_excluded (vl vr va vb vc vd vp vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vx; decide +kernel)

-- Round 7. Test the goal (¬c ∧ t).

theorem r7_premises_witness : ∃ vl vr va vb vc vd vp vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ vl vr va vb vc vd vp vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp) && (!((!vc) && vt))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r7_original_excluded (vl vr va vb vc vd vp vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp) && (!(!vc))) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vx; decide +kernel)

theorem r7_probe1_witness : ∃ vl vr va vb vc vd vp vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r7_probe2_excluded (vl vr va vb vc vd vp vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vx; decide +kernel)

-- Round 8. Set the alternative premise to ¬q.

theorem r8_premises_witness : ∃ vl vr va vb vc vd vp vq vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp && (!vq)) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vl vr va vb vc vd vp vq vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp && (!vq)) && (!((!vc) && vt))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, false, by decide⟩

theorem r8_original_excluded (vl vr va vb vc vd vp vq vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp && (!vq)) && (!(!vc))) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vq vx; decide +kernel)

theorem r8_probe1_witness : ∃ vl vr va vb vc vd vp vq vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp && (!vq)) && ((va && (!vb)) && (((!vc) && vp) &&
      (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, false, by decide⟩

theorem r8_probe2_excluded (vl vr va vb vc vd vp vq vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && (!vb) && vp && (!vq)) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vq vx; decide +kernel)

-- Round 9. Remove the isolation premise.

theorem r9_premises_witness : ∃ vl vr va vb vc vd vp vq vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp && (!vq)) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vl vr va vb vc vd vp vq vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp && (!vq)) && (!((!vc) && vt))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, false, by decide⟩

theorem r9_original_witness : ∃ vl vr va vb vc vd vp vq vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp && (!vq)) && (!(!vc))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vl vr va vb vc vd vp vq vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp && (!vq)) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, false, by decide⟩

theorem r9_probe2_excluded (vl vr va vb vc vd vp vq vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp && (!vq)) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vq vx; decide +kernel)

-- Round 10. Test the goal c → (b ∧ ¬q).

theorem r10_premises_witness : ∃ vl vr va vb vc vd vp vq vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp && (!vq)) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r10_conclusion_excluded (vl vr va vb vc vd vp vq vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp && (!vq)) && (!((!vc) || (vb && (!vq))))) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vq vx; decide +kernel)

theorem r10_original_witness : ∃ vl vr va vb vc vd vp vq vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp && (!vq)) && (!(!vc))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vl vr va vb vc vd vp vq vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp && (!vq)) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, false, by decide⟩

theorem r10_probe2_excluded (vl vr va vb vc vd vp vq vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp && (!vq)) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vq vx; decide +kernel)

-- Round 11. Remove the alternative premise.

theorem r11_premises_witness : ∃ vl vr va vb vc vd vp vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ vl vr va vb vc vd vp vq vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp) && (!((!vc) || (vb && (!vq))))) = true := by
  exact ⟨true, true, true, true, true, true, true, true, false, by decide⟩

theorem r11_original_witness : ∃ vl vr va vb vc vd vp vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp) && (!(!vc))) = true := by
  exact ⟨true, true, true, true, true, true, true, false, by decide⟩

theorem r11_probe1_witness : ∃ vl vr va vb vc vd vp vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r11_probe2_excluded (vl vr va vb vc vd vp vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && va && vp) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vx; decide +kernel)

-- Round 12. Remove the use premise.

theorem r12_premises_witness : ∃ vl vr va vb vc vd vp vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && vp) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r12_conclusion_witness : ∃ vl vr va vb vc vd vp vq vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && vp) && (!((!vc) || (vb && (!vq))))) = true := by
  exact ⟨true, true, false, true, true, true, true, true, false, by decide⟩

theorem r12_original_witness : ∃ vl vr va vb vc vd vp vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && vp) && (!(!vc))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem r12_probe1_witness : ∃ vl vr va vb vc vd vp vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && vp) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r12_probe2_excluded (vl vr va vb vc vd vp vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && vp) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vx; decide +kernel)

-- Round 13. Test the goal (c → b) ∧ (¬c → a).

theorem r13_premises_witness : ∃ vl vr va vb vc vd vp vx : Bool,
    (vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && vp) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r13_conclusion_excluded (vl vr va vb vc vd vp vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && vp) && (!(((!vc) || vb) && ((!(!vc)) || va)))) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vx; decide +kernel)

theorem r13_original_witness : ∃ vl vr va vb vc vd vp vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && vp) && (!(!vc))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem r13_probe1_witness : ∃ vl vr va vb vc vd vp vt vx : Bool,
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && vp) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, by decide⟩

theorem r13_probe2_excluded (vl vr va vb vc vd vp vx : Bool) :
    ((vl && ((vl == vr) && (vc == vd)) && (vr == (va || vb)) && (vd == (vx || vb)) &&
      (!vx) && vp) && (((!vb) && (!vx)) && vc)) = false := by
  first
  | grind
  | (revert vl vr va vb vc vd vp vx; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vc : Bool,
    ((!vc)) = true := by
  exact ⟨false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vp vt : Bool,
    (((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem p2_possible : ∃ vb vc vx : Bool,
    ((!(((!vb) && (!vx)) && vc))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vp vt : Bool,
    ((!vc) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem g_p2_possible : ∃ vb vc vx : Bool,
    ((!vc) && (!(((!vb) && (!vx)) && vc))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vp vt vx : Bool,
    ((!(((!vb) && (!vx)) && vc)) && ((va && (!vb)) && (((!vc) && vp) && (!vt)))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vp vt vx : Bool,
    ((!vc) && (!(((!vb) && (!vx)) && vc)) && ((va && (!vb)) && (((!vc) && vp) &&
      (!vt)))) = true := by
  exact ⟨true, false, false, true, false, false, by decide⟩

end Philosophy.Tests.Boolean.SecondWay
