module

import Init

/-!
# Newcomb and Nozick · One box or two?

Can the same predictor reward an early policy and a late deviation differently?

Two equally weighted players. A takes one box and B takes both. Both forecasts are accurate.
Compare switching each player at the table with replacing their policy before examination. One
prize exceeds two bonuses. Each intervention changes the selected act as stipulated.

## Boolean variables

* `va` — A's factual box full
* `vb` — B's factual box full
* `vx` — A's box full after late switch to both
* `vy` — B's box full after late switch to one
* `vu` — A's box full after early switch to both
* `vv` — B's box full after early switch to one
* `vr` — exam observes replacement policy
* `vt` — tracking certificate in force for observed replacements, with strength set by the
  reading rule

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* record — `a ∧ ¬b`
* sealed — `(x ↔ a) ∧ (y ↔ b)`
* reading — `(r ∧ t) → (¬u ∧ v)`

Initial goal G — `(a ∧ ¬x) ∨ (y ∧ ¬b)`

* P1 (allow) — `((¬u ∧ v) ∧ x) ∧ ¬y`
* P2 (allow) — `(u ∧ ¬v) ∧ (x ∧ ¬y)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Newcomb

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && (!((va && (!vx)) || (vy && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r0_probe2_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && ((vu && (!vv)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

-- Round 1. Test the goal (x ↔ a) ∧ (¬y ∧ ¬b).

theorem r1_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r1_conclusion_excluded (va vb vx vy vu vv vr vt : Bool) :
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && (!((vx == va) && ((!vy) && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv vr vt; decide +kernel)

theorem r1_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && (!((va && (!vx)) || (vy && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r1_probe2_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && ((vu && (!vv)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

-- Round 2. Test the goal (a ∧ ¬u) ∨ (v ∧ ¬b).

theorem r2_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && (!((va && (!vu)) || (vv && (!vb))))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

theorem r2_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && (!((va && (!vx)) || (vy && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, false, false, by decide⟩

theorem r2_probe2_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv)))
      && ((vu && (!vv)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

-- Round 3. Set the inspect premise to r.

theorem r3_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr) && (!((va && (!vu)) || (vv && (!vb))))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

theorem r3_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr) && (!((va && (!vx)) || (vy && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r3_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr) && ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, by decide⟩

theorem r3_probe2_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr) && ((vu && (!vv)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, false, true, false, by decide⟩

-- Round 4. Set the fidelity premise to t.

theorem r4_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr && vt) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r4_conclusion_excluded (va vb vx vy vu vv vr vt : Bool) :
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr && vt) && (!((va && (!vu)) || (vv && (!vb))))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv vr vt; decide +kernel)

theorem r4_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr && vt) && (!((va && (!vx)) || (vy && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r4_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr && vt) && ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r4_probe2_excluded (va vb vx vy vu vv vr vt : Bool) :
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr && vt) && ((vu && (!vv)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv vr vt; decide +kernel)

-- Round 5. Test the goal ((¬u ∧ v) ∧ (x ↔ a)) ∧ (y ↔ b).

theorem r5_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr && vt) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r5_conclusion_excluded (va vb vx vy vu vv vr vt : Bool) :
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr && vt) && (!((((!vu) && vv) && (vx == va)) && (vy == vb)))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv vr vt; decide +kernel)

theorem r5_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr && vt) && (!((va && (!vx)) || (vy && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r5_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr && vt) && ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r5_probe2_excluded (va vb vx vy vu vv vr vt : Bool) :
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) && vv))
      && vr && vt) && ((vu && (!vv)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv vr vt; decide +kernel)

-- Round 6. Set the reading premise to (r ∧ t) → (¬u ∨ v).

theorem r6_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vr && vt) = true := by
  exact ⟨true, false, true, false, false, false, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vr && vt) && (!((((!vu) && vv) && (vx == va)) && (vy == vb)))) = true := by
  exact ⟨true, false, true, false, false, false, true, true, by decide⟩

theorem r6_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vr && vt) && (!((va && (!vx)) || (vy && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, true, true, by decide⟩

theorem r6_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vr && vt) && ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r6_probe2_excluded (va vb vx vy vu vv vr vt : Bool) :
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vr && vt) && ((vu && (!vv)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv vr vt; decide +kernel)

-- Round 7. Test the goal ((a ∧ ¬u) ∨ (v ∧ ¬b)) ∧ ((x ↔ a) ∧ (y ↔ b)).

theorem r7_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vr && vt) = true := by
  exact ⟨true, false, true, false, false, false, true, true, by decide⟩

theorem r7_conclusion_excluded (va vb vx vy vu vv vr vt : Bool) :
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vr && vt) && (!(((va && (!vu)) || (vv && (!vb))) && ((vx == va) && (vy ==
      vb))))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv vr vt; decide +kernel)

theorem r7_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vr && vt) && (!((va && (!vx)) || (vy && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, true, true, by decide⟩

theorem r7_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vr && vt) && ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r7_probe2_excluded (va vb vx vy vu vv vr vt : Bool) :
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vr && vt) && ((vu && (!vv)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv vr vt; decide +kernel)

-- Round 8. Remove the inspect premise.

theorem r8_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt) = true := by
  exact ⟨true, false, true, false, false, false, false, true, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt) && (!(((va && (!vu)) || (vv && (!vb))) && ((vx == va) && (vy == vb))))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r8_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt) && (!((va && (!vx)) || (vy && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, false, true, by decide⟩

theorem r8_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt) && ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, false, true, by decide⟩

theorem r8_probe2_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt) && ((vu && (!vv)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

-- Round 9. Set the alternate premise to ¬r → ((u ↔ a) ∧ (v ↔ b)).

theorem r9_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt && ((!(!vr)) || ((vu == va) && (vv == vb)))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt && ((!(!vr)) || ((vu == va) && (vv == vb)))) && (!(((va && (!vu)) || (vv
      && (!vb))) && ((vx == va) && (vy == vb))))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r9_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt && ((!(!vr)) || ((vu == va) && (vv == vb)))) && (!((va && (!vx)) || (vy &&
      (!vb))))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r9_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt && ((!(!vr)) || ((vu == va) && (vv == vb)))) && ((((!vu) && vv) && vx) &&
      (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r9_probe2_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt && ((!(!vr)) || ((vu == va) && (vv == vb)))) && ((vu && (!vv)) && (vx &&
      (!vy)))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

-- Round 10. Test the goal ¬r → ((u ∧ ¬v) ∧ (x ∧ ¬y)).

theorem r10_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt && ((!(!vr)) || ((vu == va) && (vv == vb)))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r10_conclusion_excluded (va vb vx vy vu vv vr vt : Bool) :
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt && ((!(!vr)) || ((vu == va) && (vv == vb)))) && (!((!(!vr)) || ((vu &&
      (!vv)) && (vx && (!vy)))))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv vr vt; decide +kernel)

theorem r10_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt && ((!(!vr)) || ((vu == va) && (vv == vb)))) && (!((va && (!vx)) || (vy &&
      (!vb))))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r10_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt && ((!(!vr)) || ((vu == va) && (vv == vb)))) && ((((!vu) && vv) && vx) &&
      (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r10_probe2_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && ((vx == va) && (vy == vb)) && ((!(vr && vt)) || ((!vu) || vv))
      && vt && ((!(!vr)) || ((vu == va) && (vv == vb)))) && ((vu && (!vv)) && (vx &&
      (!vy)))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

-- Round 11. Set the sealed premise to x ↔ a.

theorem r11_premises_witness : ∃ va vb vx vu vv vr vt : Bool,
    ((va && (!vb)) && (vx == va) && ((!(vr && vt)) || ((!vu) || vv)) && vt &&
      ((!(!vr)) || ((vu == va) && (vv == vb)))) = true := by
  exact ⟨true, false, true, true, false, false, true, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && (vx == va) && ((!(vr && vt)) || ((!vu) || vv)) && vt &&
      ((!(!vr)) || ((vu == va) && (vv == vb)))) && (!((!(!vr)) || ((vu && (!vv)) &&
      (vx && (!vy)))))) = true := by
  exact ⟨true, false, true, true, true, false, false, true, by decide⟩

theorem r11_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && (vx == va) && ((!(vr && vt)) || ((!vu) || vv)) && vt &&
      ((!(!vr)) || ((vu == va) && (vv == vb)))) && (!((va && (!vx)) || (vy &&
      (!vb))))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r11_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && (vx == va) && ((!(vr && vt)) || ((!vu) || vv)) && vt &&
      ((!(!vr)) || ((vu == va) && (vv == vb)))) && ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r11_probe2_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && (vx == va) && ((!(vr && vt)) || ((!vu) || vv)) && vt &&
      ((!(!vr)) || ((vu == va) && (vv == vb)))) && ((vu && (!vv)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

-- Round 12. Set the custody premise to ¬r → (y → b).

theorem r12_premises_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    ((va && (!vb)) && (vx == va) && ((!(vr && vt)) || ((!vu) || vv)) && vt &&
      ((!(!vr)) || ((vu == va) && (vv == vb))) && ((!(!vr)) || ((!vy) || vb))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r12_conclusion_excluded (va vb vx vy vu vv vr vt : Bool) :
    (((va && (!vb)) && (vx == va) && ((!(vr && vt)) || ((!vu) || vv)) && vt &&
      ((!(!vr)) || ((vu == va) && (vv == vb))) && ((!(!vr)) || ((!vy) || vb))) &&
      (!((!(!vr)) || ((vu && (!vv)) && (vx && (!vy)))))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv vr vt; decide +kernel)

theorem r12_original_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && (vx == va) && ((!(vr && vt)) || ((!vu) || vv)) && vt &&
      ((!(!vr)) || ((vu == va) && (vv == vb))) && ((!(!vr)) || ((!vy) || vb))) &&
      (!((va && (!vx)) || (vy && (!vb))))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

theorem r12_probe1_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && (vx == va) && ((!(vr && vt)) || ((!vu) || vv)) && vt &&
      ((!(!vr)) || ((vu == va) && (vv == vb))) && ((!(!vr)) || ((!vy) || vb))) &&
      ((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r12_probe2_witness : ∃ va vb vx vy vu vv vr vt : Bool,
    (((va && (!vb)) && (vx == va) && ((!(vr && vt)) || ((!vu) || vv)) && vt &&
      ((!(!vr)) || ((vu == va) && (vv == vb))) && ((!(!vr)) || ((!vy) || vb))) && ((vu
      && (!vv)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, true, false, false, true, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb vx vy : Bool,
    (((va && (!vx)) || (vy && (!vb)))) = true := by
  exact ⟨true, false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vx vy vu vv : Bool,
    (((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem p2_for_p2_possible : ∃ vx vy vu vv : Bool,
    (((vu && (!vv)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vx vy vu vv : Bool) :
    (((va && (!vx)) || (vy && (!vb))) && ((((!vu) && vv) && vx) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv; decide +kernel)

theorem g_p2_for_p2_impossible (va vb vx vy vu vv : Bool) :
    (((va && (!vx)) || (vy && (!vb))) && ((vu && (!vv)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv; decide +kernel)

theorem p1_p2_for_p1_possible : ∃ vx vy vu vv : Bool,
    (((((!vu) && vv) && vx) && (!vy))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem p1_p2_for_p2_possible : ∃ vx vy vu vv : Bool,
    (((vu && (!vv)) && (vx && (!vy)))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vx vy vu vv : Bool) :
    (((va && (!vx)) || (vy && (!vb))) && ((((!vu) && vv) && vx) && (!vy))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv; decide +kernel)

theorem g_p1_p2_for_p2_impossible (va vb vx vy vu vv : Bool) :
    (((va && (!vx)) || (vy && (!vb))) && ((vu && (!vv)) && (vx && (!vy)))) = false := by
  first
  | grind
  | (revert va vb vx vy vu vv; decide +kernel)

end Philosophy.Tests.Boolean.Newcomb
