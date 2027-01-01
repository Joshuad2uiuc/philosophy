module

import Init

/-!
# Plato · The Euthyphro dilemma

Does silence under a veto reveal reciprocal dependence?

Two gods reconsider one previously approved act from no votes. Each has a possible independent
motive and can defer to the other. When present, a collective veto prevents both votes
throughout. Round two expression requires motivation and no veto. Two rounds test regeneration
of public approval only.

## Boolean variables

* `va` — A independently motivated
* `vb` — B independently motivated
* `vv` — veto in force
* `vp` — A votes in round one
* `vq` — B votes in round one
* `vx` — A motivated in round two
* `vy` — B motivated in round two
* `vd` — deference can use private motives
* `vr` — A reports independent motive

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* start — `((p ↔ (a ∧ ¬v)) ∧ (q ↔ (b ∧ ¬v)))`
* motives — `((x ↔ (a ∨ (q ∨ (d ∧ b)))) ∧ (y ↔ (b ∨ (p ∨ (d ∧ a)))))`
* public — `¬d`
* inhibition — `v`
* silence — `(¬p ∧ ¬q)`

Initial goal G — `(¬a ∧ ¬b)`

* P1 (allow) — `(((a ∧ ¬b) ∧ v) ∧ ((¬p ∧ ¬q) ∧ (x ∧ ¬y)))`
* P2 (forbid) — `((¬a ∧ ¬b) ∧ (x ∨ y))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Euthyphro

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vv vp vq vx vy vd : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) &&
      (!vq))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vv vp vq vx vy vd : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) &&
      (!vq))) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vv vp vq vx vy vd : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) &&
      (!vq))) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r0_probe2_excluded (va vb vv vp vq vx vy vd : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) &&
      (!vq))) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd; decide +kernel)

-- Round 1. Set the asymmetry premise to ¬b.

theorem r1_premises_witness : ∃ va vb vv vp vq vx vy vd : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb)) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vv vp vq vx vy vd : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb)) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vv vp vq vx vy vd : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb)) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r1_probe2_excluded (va vb vv vp vq vx vy vd : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb)) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd; decide +kernel)

-- Round 2. Set the testimony premise to r.

theorem r2_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr) = true := by
  exact ⟨false, false, true, false, false, false, false, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, true, by decide⟩

theorem r2_probe1_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx &&
      (!vy))))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, true, by decide⟩

theorem r2_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 3. Set the credibility premise to r → a.

theorem r3_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr && ((!vr) || va)) = true := by
  exact ⟨true, false, true, false, false, true, false, false, true, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr && ((!vr) || va)) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, true, by decide⟩

theorem r3_probe1_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr && ((!vr) || va)) && (((va && (!vb)) && vv) && (((!vp) && (!vq))
      && (vx && (!vy))))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, true, by decide⟩

theorem r3_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr && ((!vr) || va)) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 4. Test the goal (x ∧ y).

theorem r4_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr && ((!vr) || va)) = true := by
  exact ⟨true, false, true, false, false, true, false, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr && ((!vr) || va)) && (!(vx && vy))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, true, by decide⟩

theorem r4_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr && ((!vr) || va)) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, true, by decide⟩

theorem r4_probe1_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr && ((!vr) || va)) && (((va && (!vb)) && vv) && (((!vp) && (!vq))
      && (vx && (!vy))))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, true, by decide⟩

theorem r4_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vv && ((!vp) && (!vq))
      && (!vb) && vr && ((!vr) || va)) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 5. Set the public premise to d.

theorem r5_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr && ((!vr) || va)) = true := by
  exact ⟨true, false, true, false, false, true, true, true, true, by decide⟩

theorem r5_conclusion_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr && ((!vr) || va)) && (!(vx && vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r5_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr && ((!vr) || va)) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, true, by decide⟩

theorem r5_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr && ((!vr) || va)) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) &&
      (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r5_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr && ((!vr) || va)) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 6. Test the goal ((x ∧ y) ∧ ¬v).

theorem r6_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr && ((!vr) || va)) = true := by
  exact ⟨true, false, true, false, false, true, true, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr && ((!vr) || va)) && (!((vx && vy) && (!vv)))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, true, by decide⟩

theorem r6_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr && ((!vr) || va)) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, true, by decide⟩

theorem r6_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr && ((!vr) || va)) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) &&
      (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r6_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr && ((!vr) || va)) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 7. Remove the credibility premise.

theorem r7_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr) = true := by
  exact ⟨false, false, true, false, false, false, false, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr) && (!((vx && vy) && (!vv)))) = true := by
  exact ⟨false, false, true, false, false, false, false, true, true, by decide⟩

theorem r7_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, true, by decide⟩

theorem r7_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r7_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && vv && ((!vp) && (!vq)) &&
      (!vb) && vr) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 8. Remove the inhibition premise.

theorem r8_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && ((!vp) && (!vq)) && (!vb)
      && vr) = true := by
  exact ⟨false, false, false, false, false, false, false, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && ((!vp) && (!vq)) && (!vb)
      && vr) && (!((vx && vy) && (!vv)))) = true := by
  exact ⟨false, false, false, false, false, false, false, true, true, by decide⟩

theorem r8_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && ((!vp) && (!vq)) && (!vb)
      && vr) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, true, by decide⟩

theorem r8_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && ((!vp) && (!vq)) && (!vb)
      && vr) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r8_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && ((!vp) && (!vq)) && (!vb)
      && vr) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 9. Remove the silence premise.

theorem r9_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr) = true := by
  exact ⟨false, false, false, false, false, false, false, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr) && (!((vx &&
      vy) && (!vv)))) = true := by
  exact ⟨false, false, false, false, false, false, false, true, true, by decide⟩

theorem r9_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr) && (!((!va)
      && (!vb)))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, true, by decide⟩

theorem r9_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr) && (((va &&
      (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r9_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr) && (((!va)
      && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 10. Set the inhibition premise to ¬v.

theorem r10_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr && (!vv)) = true := by
  exact ⟨false, false, false, false, false, false, false, true, true, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr && (!vv)) &&
      (!((vx && vy) && (!vv)))) = true := by
  exact ⟨false, false, false, false, false, false, false, true, true, by decide⟩

theorem r10_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr && (!vv)) &&
      (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, false, true, false, true, true, true, true, by decide⟩

theorem r10_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr && (!vv)) &&
      (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r10_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr && (!vv)) &&
      (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 11. Set the credibility premise to r → a.

theorem r11_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr && (!vv) &&
      ((!vr) || va)) = true := by
  exact ⟨true, false, false, true, false, true, true, true, true, by decide⟩

theorem r11_conclusion_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr && (!vv) &&
      ((!vr) || va)) && (!((vx && vy) && (!vv)))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r11_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr && (!vv) &&
      ((!vr) || va)) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, false, true, false, true, true, true, true, by decide⟩

theorem r11_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr && (!vv) &&
      ((!vr) || va)) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx &&
      (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r11_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && vd && (!vb) && vr && (!vv) &&
      ((!vr) || va)) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 12. Set the public premise to ¬d.

theorem r12_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && ((!vr) || va)) = true := by
  exact ⟨true, false, false, true, false, true, true, false, true, by decide⟩

theorem r12_conclusion_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && ((!vr) || va)) && (!((vx && vy) && (!vv)))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r12_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && ((!vr) || va)) && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, false, true, false, true, true, false, true, by decide⟩

theorem r12_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && ((!vr) || va)) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx &&
      (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r12_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && ((!vr) || va)) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 13. Remove the credibility premise.

theorem r13_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, true, by decide⟩

theorem r13_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv))
      && (!((vx && vy) && (!vv)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, true, by decide⟩

theorem r13_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv))
      && (!((!va) && (!vb)))) = true := by
  exact ⟨true, false, false, true, false, true, true, false, true, by decide⟩

theorem r13_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv))
      && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r13_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv))
      && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 14. Set the basis premise to ¬a.

theorem r14_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && (!va)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, true, by decide⟩

theorem r14_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && (!va)) && (!((vx && vy) && (!vv)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, true, by decide⟩

theorem r14_original_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && (!va)) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r14_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && (!va)) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r14_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && (!va)) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 15. Test the goal (¬x ∧ ¬y).

theorem r15_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && (!va)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, true, by decide⟩

theorem r15_conclusion_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && (!va)) && (!((!vx) && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r15_original_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && (!va)) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r15_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && (!va)) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r15_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && (!vb) && vr && (!vv)
      && (!va)) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Round 16. Set the asymmetry premise to b.

theorem r16_premises_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    (((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vb && vr && (!vv) &&
      (!va)) = true := by
  exact ⟨false, true, false, false, true, true, true, false, true, by decide⟩

theorem r16_conclusion_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vb && vr && (!vv) &&
      (!va)) && (!((!vx) && (!vy)))) = true := by
  exact ⟨false, true, false, false, true, true, true, false, true, by decide⟩

theorem r16_original_witness : ∃ va vb vv vp vq vx vy vd vr : Bool,
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vb && vr && (!vv) &&
      (!va)) && (!((!va) && (!vb)))) = true := by
  exact ⟨false, true, false, false, true, true, true, false, true, by decide⟩

theorem r16_probe1_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vb && vr && (!vv) &&
      (!va)) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

theorem r16_probe2_excluded (va vb vv vp vq vx vy vd vr : Bool) :
    ((((vp == (va && (!vv))) && (vq == (vb && (!vv)))) && ((vx == (va || (vq || (vd &&
      vb)))) && (vy == (vb || (vp || (vd && va))))) && (!vd) && vb && vr && (!vv) &&
      (!va)) && (((!va) && (!vb)) && (vx || vy))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy vd vr; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb : Bool,
    (((!va) && (!vb))) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vv vp vq vx vy : Bool,
    ((((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx && (!vy))))) = true := by
  exact ⟨true, false, true, false, false, true, false, by decide⟩

theorem p2_possible : ∃ va vb vx vy : Bool,
    ((!(((!va) && (!vb)) && (vx || vy)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vv vp vq vx vy : Bool) :
    (((!va) && (!vb)) && (((va && (!vb)) && vv) && (((!vp) && (!vq)) && (vx &&
      (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy; decide +kernel)

theorem g_p2_possible : ∃ va vb vx vy : Bool,
    (((!va) && (!vb)) && (!(((!va) && (!vb)) && (vx || vy)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vv vp vq vx vy : Bool,
    ((!(((!va) && (!vb)) && (vx || vy))) && (((va && (!vb)) && vv) && (((!vp) &&
      (!vq)) && (vx && (!vy))))) = true := by
  exact ⟨true, false, true, false, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vv vp vq vx vy : Bool) :
    (((!va) && (!vb)) && (!(((!va) && (!vb)) && (vx || vy))) && (((va && (!vb)) && vv)
      && (((!vp) && (!vq)) && (vx && (!vy))))) = false := by
  first
  | grind
  | (revert va vb vv vp vq vx vy; decide +kernel)

end Philosophy.Tests.Boolean.Euthyphro
