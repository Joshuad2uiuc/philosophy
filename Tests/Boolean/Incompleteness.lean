module

import Init

/-!
# Gödel · Incompleteness

Can a proof test reject opposites yet lose modus ponens?

Three evaluation points give truth values for A and B. One test accepts a formula when at least
two points endorse it. No point endorses bottom, so distribution at negation reduces to
excluding opposing acceptances. There is no arithmetic coding here.

## Boolean variables

* `va` — A at first
* `vb` — A at second
* `vc` — A at third
* `vp` — B at first
* `vq` — B at second
* `vr` — B at third
* `vx` — test accepts A
* `vy` — test accepts negation of A
* `vz` — test accepts A implies B
* `vw` — test accepts B

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* positive — `x ↔ ((a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c))`
* negative — `y ↔ ((¬a ∧ ¬b) ∨ (¬a ∧ ¬c) ∨ (¬b ∧ ¬c))`
* conditional — `z ↔ (((¬a ∨ p) ∧ (¬b ∨ q)) ∨ ((¬a ∨ p) ∧ (¬c ∨ r)) ∨ ((¬b ∨ q) ∧ (¬c ∨ r)))`
* consequent — `w ↔ ((p ∧ q) ∨ (p ∧ r) ∨ (q ∧ r))`

Initial goal G — `¬(x ∧ y)`

* P1 (allow) — `(x ∧ z) ∧ ¬w`
* P2 (forbid) — `x ∧ y`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Incompleteness

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr)))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, false, false, by decide⟩

theorem r0_conclusion_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr)))) && (!(!(vx &&
      vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r0_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr)))) && ((vx && vz) &&
      (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r0_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr)))) && (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 1. Test the goal (x ∧ z) → w.

theorem r1_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr)))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr)))) && (!((!(vx &&
      vz)) || vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r1_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr)))) && (!(!(vx &&
      vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r1_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr)))) && ((vx && vz) &&
      (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r1_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr)))) && (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 2. Set the overlap premise to a ∧ p.

theorem r2_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp)) = true := by
  exact ⟨true, true, true, true, false, false, true, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp)) &&
      (!((!(vx && vz)) || vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r2_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp)) &&
      (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r2_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp)) &&
      ((vx && vz) && (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r2_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp)) &&
      (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 3. Set the split premise to b ∧ ¬q.

theorem r3_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq))) = true := by
  exact ⟨true, true, true, true, false, false, true, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq))) && (!((!(vx && vz)) || vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r3_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq))) && (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r3_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq))) && ((vx && vz) && (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r3_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq))) && (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 4. Set the third premise to ¬c ∧ ¬r.

theorem r4_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq)) && ((!vc) && (!vr))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq)) && ((!vc) && (!vr))) && (!((!(vx && vz)) || vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r4_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq)) && ((!vc) && (!vr))) && (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r4_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq)) && ((!vc) && (!vr))) && ((vx && vz) && (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r4_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq)) && ((!vc) && (!vr))) && (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 5. Test the goal ¬(x ∧ y) ∧ ((x ∧ z) ∧ ¬w).

theorem r5_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq)) && ((!vc) && (!vr))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r5_conclusion_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq)) && ((!vc) && (!vr))) && (!((!(vx && vy)) && ((vx && vz) &&
      (!vw))))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r5_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq)) && ((!vc) && (!vr))) && (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r5_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq)) && ((!vc) && (!vr))) && ((vx && vz) && (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r5_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq)) && ((!vc) && (!vr))) && (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 6. Remove the third premise.

theorem r6_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq))) = true := by
  exact ⟨true, true, true, true, false, false, true, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq))) && (!((!(vx && vy)) && ((vx && vz) && (!vw))))) = true := by
  exact ⟨true, true, true, true, false, false, true, false, false, false, by decide⟩

theorem r6_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq))) && (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r6_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq))) && ((vx && vz) && (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r6_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      (vb && (!vq))) && (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 7. Set the split premise to b.

theorem r7_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      vb) = true := by
  exact ⟨true, true, true, true, false, false, true, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      vb) && (!((!(vx && vy)) && ((vx && vz) && (!vw))))) = true := by
  exact ⟨true, true, true, true, false, false, true, false, false, false, by decide⟩

theorem r7_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      vb) && (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r7_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      vb) && ((vx && vz) && (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r7_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      vb) && (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 8. Test the goal (x ∧ z) → w.

theorem r8_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      vb) = true := by
  exact ⟨true, true, true, true, false, false, true, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      vb) && (!((!(vx && vz)) || vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r8_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      vb) && (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r8_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      vb) && ((vx && vz) && (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r8_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) &&
      vb) && (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 9. Set the common premise to a ↔ c.

theorem r9_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) && vb
      && (va == vc)) = true := by
  exact ⟨true, true, true, true, false, false, true, false, false, false, by decide⟩

theorem r9_conclusion_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) && vb
      && (va == vc)) && (!((!(vx && vz)) || vw))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r9_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) && vb
      && (va == vc)) && (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r9_probe1_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) && vb
      && (va == vc)) && ((vx && vz) && (!vw))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r9_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && (va && vp) && vb
      && (va == vc)) && (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 10. Set the overlap premise to a.

theorem r10_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb && (va
      == vc)) = true := by
  exact ⟨true, true, true, false, false, false, true, false, false, false, by decide⟩

theorem r10_conclusion_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb && (va
      == vc)) && (!((!(vx && vz)) || vw))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r10_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb && (va
      == vc)) && (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r10_probe1_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb && (va
      == vc)) && ((vx && vz) && (!vw))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r10_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb && (va
      == vc)) && (vx && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 11. Remove the common premise.

theorem r11_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb) = true := by
  exact ⟨true, true, false, false, false, false, true, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb) &&
      (!((!(vx && vz)) || vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r11_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb) &&
      (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r11_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb) &&
      ((vx && vz) && (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r11_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb) && (vx
      && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Round 12. Test the goal (¬(x ∧ y) ∧ (((a ∧ b) ∧ c) → (z → w))).

theorem r12_premises_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    ((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb) = true := by
  exact ⟨true, true, false, false, false, false, true, false, false, false, by decide⟩

theorem r12_conclusion_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb) &&
      (!((!(vx && vy)) && ((!((va && vb) && vc)) || ((!vz) || vw))))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r12_original_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb) &&
      (!(!(vx && vy)))) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

theorem r12_probe1_witness : ∃ va vb vc vp vq vr vx vy vz vw : Bool,
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb) &&
      ((vx && vz) && (!vw))) = true := by
  exact ⟨true, true, false, true, false, false, true, false, true, false, by decide⟩

theorem r12_probe2_excluded (va vb vc vp vq vr vx vy vz vw : Bool) :
    (((vx == (((va && vb) || (va && vc)) || (vb && vc))) && (vy == ((((!va) && (!vb))
      || ((!va) && (!vc))) || ((!vb) && (!vc)))) && (vz == (((((!va) || vp) && ((!vb)
      || vq)) || (((!va) || vp) && ((!vc) || vr))) || (((!vb) || vq) && ((!vc) ||
      vr)))) && (vw == (((vp && vq) || (vp && vr)) || (vq && vr))) && va && vb) && (vx
      && vy)) = false := by
  first
  | grind
  | (revert va vb vc vp vq vr vx vy vz vw; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vx vy : Bool,
    ((!(vx && vy))) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vx vz vw : Bool,
    (((vx && vz) && (!vw))) = true := by
  exact ⟨true, true, false, by decide⟩

theorem p2_possible : ∃ vx vy : Bool,
    ((!(vx && vy))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vx vy vz vw : Bool,
    ((!(vx && vy)) && ((vx && vz) && (!vw))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem g_p2_possible : ∃ vx vy : Bool,
    ((!(vx && vy)) && (!(vx && vy))) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vx vy vz vw : Bool,
    ((!(vx && vy)) && ((vx && vz) && (!vw))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vx vy vz vw : Bool,
    ((!(vx && vy)) && (!(vx && vy)) && ((vx && vz) && (!vw))) = true := by
  exact ⟨true, false, true, false, by decide⟩

end Philosophy.Tests.Boolean.Incompleteness
