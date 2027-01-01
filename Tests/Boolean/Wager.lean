module

import Init

/-!
# Pascal · The wager

Can a wager exploit a branch its chooser never sees?

Two equally likely signals H and T. Within a signal an independent randomizer commits with
probability zero, one half or one. Support alone decides infinite gain. A pure comparator always
commits. No conversion or finite reward ranking is modeled.

## Boolean variables

* `va` — positive acceptance on H
* `vb` — positive acceptance on T
* `vc` — certain acceptance on H
* `vd` — certain acceptance on T
* `vg` — positive posterior probability of God given H
* `vh` — positive posterior probability of God given T
* `vv` — signal visible
* `vz` — an exact proxy for the signal is visible

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* support — `((c → a) ∧ (d → b))`
* prior — `(g ∨ h)`
* observed — `v`
* policy — `(¬(v ∨ z)) → ((a ↔ b) ∧ (c ↔ d))`
* marginal — `(a ∨ b)`

Initial goal G — `((a ∧ g) ∨ (b ∧ h))`

* P1 (allow) — `(((¬v ∧ ¬z) ∧ (a ∧ b)) ∧ ((¬c ∧ ¬d) ∧ (¬g ∧ h)))`
* P2 (forbid) — `((¬v ∧ ¬z) ∧ ((c ∧ ¬b) ∨ (d ∧ ¬a)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Wager

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) || ((va
      == vb) && (vc == vd))) && (va || vb)) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb)) && (!((va && vg) || (vb && vh)))) = true := by
  exact ⟨false, true, false, false, true, false, true, false, by decide⟩

theorem r0_probe1_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb)) && ((((!vv) && (!vz)) && (va && vb))
      && (((!vc) && (!vd)) && ((!vg) && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r0_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb)) && (((!vv) && (!vz)) && ((vc &&
      (!vb)) || (vd && (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 1. Set the information premise to (¬g ∧ h).

theorem r1_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) || ((va
      == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh)) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh)) && (!((va && vg) ||
      (vb && vh)))) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r1_probe1_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh)) && ((((!vv) &&
      (!vz)) && (va && vb)) && (((!vc) && (!vd)) && ((!vg) && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r1_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh)) && (((!vv) && (!vz))
      && ((vc && (!vb)) || (vd && (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 2. Set the rates premise to ((a ∧ c) ∧ (¬b ∧ ¬d)) ∨ ((b ∧ d) ∧ (¬a ∧ ¬c)).

theorem r2_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) || ((va
      == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (((va && vc) && ((!vb)
      && (!vd))) || ((vb && vd) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc))))) && (!((va && vg) || (vb
      && vh)))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, by decide⟩

theorem r2_probe1_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc))))) && ((((!vv) && (!vz)) &&
      (va && vb)) && (((!vc) && (!vd)) && ((!vg) && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r2_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc))))) && (((!vv) && (!vz)) &&
      ((vc && (!vb)) || (vd && (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 3. Set the rates premise to ((((a ∧ c) ∧ (¬b ∧ ¬d)) ∨ ((b ∧ d) ∧ (¬a ∧ ¬c))) ∨ ((a ∧
--   b) ∧ (¬c ∧ ¬d))).

theorem r3_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) || ((va
      == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) && ((!vb)
      && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc) &&
      (!vd))))) = true := by
  exact ⟨true, true, false, false, false, true, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd))))) && (!((va && vg) || (vb && vh)))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, by decide⟩

theorem r3_probe1_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd))))) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) && (!vd)) && ((!vg)
      && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r3_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd))))) && (((!vv) && (!vz)) && ((vc && (!vb)) || (vd && (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 4. Set the observed premise to ¬v.

theorem r4_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd))))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd))))) && (!((va && vg) || (vb && vh)))) = true := by
  exact ⟨true, false, true, false, false, true, false, true, by decide⟩

theorem r4_probe1_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd))))) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) && (!vd)) && ((!vg)
      && vh)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r4_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd))))) && (((!vv) && (!vz)) && ((vc && (!vb)) || (vd && (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 5. Set the proxy premise to ¬z.

theorem r5_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd)))) && (!vz)) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r5_conclusion_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd)))) && (!vz)) && (!((va && vg) || (vb && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r5_probe1_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd)))) && (!vz)) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) && (!vd))
      && ((!vg) && vh)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r5_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd)))) && (!vz)) && (((!vv) && (!vz)) && ((vc && (!vb)) || (vd && (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 6. Test the goal ((g → c) ∧ (h → d)).

theorem r6_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd)))) && (!vz)) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd)))) && (!vz)) && (!(((!vg) || vc) && ((!vh) || vd)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r6_original_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd)))) && (!vz)) && (!((va && vg) || (vb && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r6_probe1_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd)))) && (!vz)) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) && (!vd))
      && ((!vg) && vh)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r6_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && ((((va && vc) &&
      ((!vb) && (!vd))) || ((vb && vd) && ((!va) && (!vc)))) || ((va && vb) && ((!vc)
      && (!vd)))) && (!vz)) && (((!vv) && (!vz)) && ((vc && (!vb)) || (vd && (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 7. Remove the rates premise.

theorem r7_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz)) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz)) &&
      (!(((!vg) || vc) && ((!vh) || vd)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r7_original_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz)) && (!((va
      && vg) || (vb && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r7_probe1_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz)) && ((((!vv)
      && (!vz)) && (va && vb)) && (((!vc) && (!vd)) && ((!vg) && vh)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem r7_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz)) && (((!vv)
      && (!vz)) && ((vc && (!vb)) || (vd && (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 8. Set the pure premise to ((a → c) ∧ (b → d)).

theorem r8_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) = true := by
  exact ⟨true, true, true, true, false, true, false, false, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && (!(((!vg) || vc) && ((!vh) || vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r8_original_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && (!((va && vg) || (vb && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r8_probe1_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) &&
      (!vd)) && ((!vg) && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && (!vv) && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && (((!vv) && (!vz)) && ((vc && (!vb)) || (vd &&
      (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 9. Set the observed premise to v.

theorem r9_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) || ((va
      == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va) || vc)
      && ((!vb) || vd))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && (!(((!vg) || vc) && ((!vh) || vd)))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, by decide⟩

theorem r9_original_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && (!((va && vg) || (vb && vh)))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, by decide⟩

theorem r9_probe1_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) &&
      (!vd)) && ((!vg) && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && (((!vv) && (!vz)) && ((vc && (!vb)) || (vd &&
      (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 10. Test the goal ((a ∧ g) ∨ (b ∧ h)).

theorem r10_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) || ((va
      == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va) || vc)
      && ((!vb) || vd))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && (!((va && vg) || (vb && vh)))) = true := by
  exact ⟨true, false, true, false, false, true, true, false, by decide⟩

theorem r10_probe1_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) &&
      (!vd)) && ((!vg) && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && ((!vg) && vh) && (!vz) && (((!va)
      || vc) && ((!vb) || vd))) && (((!vv) && (!vz)) && ((vc && (!vb)) || (vd &&
      (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 11. Set the information premise to (g ∧ h).

theorem r11_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) || ((va
      == vb) && (vc == vd))) && (va || vb) && (vg && vh) && (!vz) && (((!va) || vc) &&
      ((!vb) || vd))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r11_conclusion_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && (vg && vh) && (!vz) && (((!va) ||
      vc) && ((!vb) || vd))) && (!((va && vg) || (vb && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r11_probe1_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && (vg && vh) && (!vz) && (((!va) ||
      vc) && ((!vb) || vd))) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) && (!vd))
      && ((!vg) && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && (vg && vh) && (!vz) && (((!va) ||
      vc) && ((!vb) || vd))) && (((!vv) && (!vz)) && ((vc && (!vb)) || (vd &&
      (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Round 12. Test the goal ((g → c) ∧ (h → d)).

theorem r12_premises_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    ((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) || ((va
      == vb) && (vc == vd))) && (va || vb) && (vg && vh) && (!vz) && (((!va) || vc) &&
      ((!vb) || vd))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && (vg && vh) && (!vz) && (((!va) ||
      vc) && ((!vb) || vd))) && (!(((!vg) || vc) && ((!vh) || vd)))) = true := by
  exact ⟨true, false, true, false, true, true, true, false, by decide⟩

theorem r12_original_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && (vg && vh) && (!vz) && (((!va) ||
      vc) && ((!vb) || vd))) && (!((va && vg) || (vb && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r12_probe1_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && (vg && vh) && (!vz) && (((!va) ||
      vc) && ((!vb) || vd))) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) && (!vd))
      && ((!vg) && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

theorem r12_probe2_excluded (va vb vc vd vg vh vv vz : Bool) :
    (((((!vc) || va) && ((!vd) || vb)) && (vg || vh) && vv && ((!(!(vv || vz))) ||
      ((va == vb) && (vc == vd))) && (va || vb) && (vg && vh) && (!vz) && (((!va) ||
      vc) && ((!vb) || vd))) && (((!vv) && (!vz)) && ((vc && (!vb)) || (vd &&
      (!va))))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh vv vz; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb vg vh : Bool,
    (((va && vg) || (vb && vh))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd vg vh vv vz : Bool,
    (((((!vv) && (!vz)) && (va && vb)) && (((!vc) && (!vd)) && ((!vg) && vh)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem p2_possible : ∃ va vb vc vd vv vz : Bool,
    ((!(((!vv) && (!vz)) && ((vc && (!vb)) || (vd && (!va)))))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vd vg vh vv vz : Bool,
    (((va && vg) || (vb && vh)) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) &&
      (!vd)) && ((!vg) && vh)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem g_p2_possible : ∃ va vb vc vd vg vh vv vz : Bool,
    (((va && vg) || (vb && vh)) && (!(((!vv) && (!vz)) && ((vc && (!vb)) || (vd &&
      (!va)))))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd vg vh vv vz : Bool,
    ((!(((!vv) && (!vz)) && ((vc && (!vb)) || (vd && (!va))))) && ((((!vv) && (!vz))
      && (va && vb)) && (((!vc) && (!vd)) && ((!vg) && vh)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vd vg vh vv vz : Bool,
    (((va && vg) || (vb && vh)) && (!(((!vv) && (!vz)) && ((vc && (!vb)) || (vd &&
      (!va))))) && ((((!vv) && (!vz)) && (va && vb)) && (((!vc) && (!vd)) && ((!vg) &&
      vh)))) = true := by
  exact ⟨true, true, false, false, false, true, false, false, by decide⟩

end Philosophy.Tests.Boolean.Wager
