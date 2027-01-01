module

import Init

/-!
# Brandom · Incompatibility and inference

Can one compound replace the red and ripe challenge?

Test the empty-premise inference to blackberry. Each clash bit concerns one context with
blackberry added. Atomic auxiliaries and the two-claim context are coherent alone. Other
contexts are outside the comparison.

## Boolean variables

* `vr` — red singleton triggers clash
* `vp` — ripe singleton triggers clash
* `vt` — red and ripe jointly trigger clash
* `vc` — compound triggers clash
* `vh` — compound coherent alone
* `va` — two-claim test allowed
* `vb` — compound test allowed
* `ve` — test detects a counterexample

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* fruit — `(¬r ∧ (¬p ∧ t))`
* persistence — `(¬h → c)`
* menu — `(¬a ∧ ¬b)`
* detection — `(e ↔ ((r ∨ p) ∨ ((a ∧ t) ∨ (b ∧ (h ∧ c)))))`

Initial goal G — `(t → e)`

* P1 (allow) — `(t ∧ (¬r ∧ (¬p ∧ e)))`
* P2 (forbid) — `(¬t ∧ (¬r ∧ (¬p ∧ e)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Incompatibility

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && (!vb)) && (ve == ((vr
      || vp) || ((va && vt) || (vb && (vh && vc)))))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && (!vb)) && (ve == ((vr
      || vp) || ((va && vt) || (vb && (vh && vc)))))) && (!((!vt) || ve))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, by decide⟩

theorem r0_probe1_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && (!vb)) && (ve == ((vr
      || vp) || ((va && vt) || (vb && (vh && vc)))))) && (vt && ((!vr) && ((!vp) &&
      ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r0_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && (!vb)) && (ve == ((vr
      || vp) || ((va && vt) || (vb && (vh && vc)))))) && ((!vt) && ((!vr) && ((!vp) &&
      ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Round 1. Set the menu premise to (a ∧ ¬b).

theorem r1_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && (va && (!vb)) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc)))))) = true := by
  exact ⟨false, false, true, true, false, true, false, true, by decide⟩

theorem r1_conclusion_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && (va && (!vb)) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc)))))) && (!((!vt) || ve))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r1_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && (va && (!vb)) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc)))))) && (vt && ((!vr) && ((!vp) &&
      ve)))) = true := by
  exact ⟨false, false, true, true, false, true, false, true, by decide⟩

theorem r1_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && (va && (!vb)) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc)))))) && ((!vt) && ((!vr) && ((!vp) &&
      ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Round 2. Set the menu premise to (¬a ∧ b).

theorem r2_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc)))))) = true := by
  exact ⟨false, false, true, true, false, false, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc)))))) && (!((!vt) || ve))) = true := by
  exact ⟨false, false, true, true, false, false, true, false, by decide⟩

theorem r2_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc)))))) && (vt && ((!vr) && ((!vp) &&
      ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r2_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc)))))) && ((!vt) && ((!vr) && ((!vp) &&
      ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Round 3. Set the coherence premise to h.

theorem r3_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh) && (!((!vt) || ve))) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r3_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh) && (vt && ((!vr) && ((!vp) &&
      ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r3_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh) && ((!vt) && ((!vr) && ((!vp)
      && ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Round 4. Set the meaning premise to (c ↔ r).

theorem r4_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && (vc == vr)) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r4_conclusion_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && (vc == vr)) && (!((!vt) ||
      ve))) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r4_probe1_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && (vc == vr)) && (vt &&
      ((!vr) && ((!vp) && ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r4_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && (vc == vr)) && ((!vt) &&
      ((!vr) && ((!vp) && ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Round 5. Test the goal (t ∧ ¬e).

theorem r5_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && (vc == vr)) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r5_conclusion_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && (vc == vr)) && (!(vt &&
      (!ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r5_original_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && (vc == vr)) && (!((!vt) ||
      ve))) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r5_probe1_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && (vc == vr)) && (vt &&
      ((!vr) && ((!vp) && ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r5_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && (vc == vr)) && ((!vt) &&
      ((!vr) && ((!vp) && ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Round 6. Set the meaning premise to (c → t).

theorem r6_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vc) || vt)) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r6_conclusion_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vc) || vt)) && (!(vt &&
      (!ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r6_original_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vc) || vt)) && (!((!vt)
      || ve))) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r6_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vc) || vt)) && (vt &&
      ((!vr) && ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r6_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vc) || vt)) && ((!vt) &&
      ((!vr) && ((!vp) && ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Round 7. Test the goal (t ↔ e).

theorem r7_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vc) || vt)) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vc) || vt)) && (!(vt ==
      ve))) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r7_original_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vc) || vt)) && (!((!vt)
      || ve))) = true := by
  exact ⟨false, false, true, false, true, false, true, false, by decide⟩

theorem r7_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vc) || vt)) && (vt &&
      ((!vr) && ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r7_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vc) || vt)) && ((!vt) &&
      ((!vr) && ((!vp) && ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Round 8. Set the meaning premise to (t → c).

theorem r8_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vt) || vc)) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r8_conclusion_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vt) || vc)) && (!(vt ==
      ve))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r8_original_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vt) || vc)) && (!((!vt)
      || ve))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r8_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vt) || vc)) && (vt &&
      ((!vr) && ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r8_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && vh && ((!vt) || vc)) && ((!vt) &&
      ((!vr) && ((!vp) && ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Round 9. Remove the coherence premise.

theorem r9_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) = true := by
  exact ⟨false, false, true, true, false, false, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && (!(vt == ve))) = true := by
  exact ⟨false, false, true, true, false, false, true, false, by decide⟩

theorem r9_original_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && (!((!vt) ||
      ve))) = true := by
  exact ⟨false, false, true, true, false, false, true, false, by decide⟩

theorem r9_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && (vt && ((!vr)
      && ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r9_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && ((!vp) && vt)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr ||
      vp) || ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && ((!vt) &&
      ((!vr) && ((!vp) && ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Round 10. Set the fruit premise to (¬r ∧ ¬p).

theorem r10_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) = true := by
  exact ⟨false, false, false, true, false, false, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && (!(vt == ve))) = true := by
  exact ⟨false, false, true, true, false, false, true, false, by decide⟩

theorem r10_original_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && (!((!vt) || ve))) = true := by
  exact ⟨false, false, true, true, false, false, true, false, by decide⟩

theorem r10_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && (vt && ((!vr) &&
      ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r10_probe2_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && ((!vt) && ((!vr) &&
      ((!vp) && ve)))) = true := by
  exact ⟨false, false, false, true, true, false, true, true, by decide⟩

-- Round 11. Test the goal (t → e).

theorem r11_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) = true := by
  exact ⟨false, false, false, true, false, false, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && (!((!vt) || ve))) = true := by
  exact ⟨false, false, true, true, false, false, true, false, by decide⟩

theorem r11_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && (vt && ((!vr) &&
      ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r11_probe2_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc)) && ((!vt) && ((!vr) &&
      ((!vp) && ve)))) = true := by
  exact ⟨false, false, false, true, true, false, true, true, by decide⟩

-- Round 12. Set the coherence premise to h.

theorem r12_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc) && vh) = true := by
  exact ⟨false, false, false, false, true, false, true, false, by decide⟩

theorem r12_conclusion_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc) && vh) && (!((!vt) ||
      ve))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r12_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc) && vh) && (vt && ((!vr) &&
      ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r12_probe2_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc) && vh) && ((!vt) && ((!vr)
      && ((!vp) && ve)))) = true := by
  exact ⟨false, false, false, true, true, false, true, true, by decide⟩

-- Round 13. Test the goal (e → t).

theorem r13_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc) && vh) = true := by
  exact ⟨false, false, false, false, true, false, true, false, by decide⟩

theorem r13_conclusion_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc) && vh) && (!((!ve) ||
      vt))) = true := by
  exact ⟨false, false, false, true, true, false, true, true, by decide⟩

theorem r13_original_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc) && vh) && (!((!vt) ||
      ve))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r13_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc) && vh) && (vt && ((!vr) &&
      ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r13_probe2_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && ((!vt) || vc) && vh) && ((!vt) && ((!vr)
      && ((!vp) && ve)))) = true := by
  exact ⟨false, false, false, true, true, false, true, true, by decide⟩

-- Round 14. Set the meaning premise to (t ↔ c).

theorem r14_premises_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    (((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && (vt == vc) && vh) = true := by
  exact ⟨false, false, false, false, true, false, true, false, by decide⟩

theorem r14_conclusion_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && (vt == vc) && vh) && (!((!ve) || vt))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r14_original_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && (vt == vc) && vh) && (!((!vt) || ve))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

theorem r14_probe1_witness : ∃ vr vp vt vc vh va vb ve : Bool,
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && (vt == vc) && vh) && (vt && ((!vr) &&
      ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, true, false, true, true, by decide⟩

theorem r14_probe2_excluded (vr vp vt vc vh va vb ve : Bool) :
    ((((!vr) && (!vp)) && ((!(!vh)) || vc) && ((!va) && vb) && (ve == ((vr || vp) ||
      ((va && vt) || (vb && (vh && vc))))) && (vt == vc) && vh) && ((!vt) && ((!vr) &&
      ((!vp) && ve)))) = false := by
  first
  | grind
  | (revert vr vp vt vc vh va vb ve; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vt ve : Bool,
    (((!vt) || ve)) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vr vp vt ve : Bool,
    ((vt && ((!vr) && ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem p2_possible : ∃ vr vp vt ve : Bool,
    ((!((!vt) && ((!vr) && ((!vp) && ve))))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vr vp vt ve : Bool,
    (((!vt) || ve) && (vt && ((!vr) && ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem g_p2_possible : ∃ vr vp vt ve : Bool,
    (((!vt) || ve) && (!((!vt) && ((!vr) && ((!vp) && ve))))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vr vp vt ve : Bool,
    ((!((!vt) && ((!vr) && ((!vp) && ve)))) && (vt && ((!vr) && ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vr vp vt ve : Bool,
    (((!vt) || ve) && (!((!vt) && ((!vr) && ((!vp) && ve)))) && (vt && ((!vr) &&
      ((!vp) && ve)))) = true := by
  exact ⟨false, false, true, true, by decide⟩

end Philosophy.Tests.Boolean.Incompatibility
