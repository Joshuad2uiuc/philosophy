module

import Init

/-!
# Descartes · The real distinction of mind and body

Must every way of isolating a mind respect its idea?

A reference mind thinks and lacks extension. A and B are distinct possible creations containing
just that mind. The only denial tested is extension. Which worlds God can create is held fixed.

## Boolean variables

* `va` — mind thinks in A
* `vb` — mind thinks in B
* `vc` — mind extended in A
* `vd` — mind extended in B
* `ve` — thought principal in A
* `vf` — thought principal in B
* `vg` — extension principal in A
* `vh` — extension principal in B

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* thought — `(a ∧ b)`
* priority — `((e → a) ∧ (f → b))`
* extent — `((g → c) ∧ (h → d))`

Initial goal G — `((a ∧ ¬c) ∨ (b ∧ ¬d))`

* P1 (allow) — `((a ∧ ¬c) ∧ (b ∧ d))`
* P2 (forbid) — `((e ∧ g) ∨ (f ∧ h))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.RealDistinction

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd))) = true := by
  exact ⟨true, true, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd))) && (!((va && (!vc)) || (vb && (!vd))))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd))) && ((va && (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, false, false, false, false, by decide⟩

theorem r0_probe2_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd))) && ((ve && vg) || (vf && vh))) = true := by
  exact ⟨true, true, true, false, true, false, true, false, by decide⟩

-- Round 1. Set the native premise to (e ∧ f).

theorem r1_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf)) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf)) && (!((va && (!vc)) || (vb && (!vd))))) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf)) && ((va && (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, true, true, false, false, by decide⟩

theorem r1_probe2_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf)) && ((ve && vg) || (vf && vh))) = true := by
  exact ⟨true, true, true, false, true, true, true, false, by decide⟩

-- Round 2. Set the unique premise to (¬(e ∧ g) ∧ ¬(f ∧ h)).

theorem r2_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh)))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh)))) && (!((va && (!vc)) ||
      (vb && (!vd))))) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh)))) && ((va && (!vc)) && (vb
      && vd))) = true := by
  exact ⟨true, true, false, true, true, true, false, false, by decide⟩

theorem r2_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh)))) && ((ve && vg) || (vf &&
      vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 3. Set the bridge premise to (c → g).

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && ((!vc) || vg)) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && ((!vc) || vg)) &&
      (!((va && (!vc)) || (vb && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r3_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && ((!vc) || vg)) && ((va
      && (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, true, true, false, false, by decide⟩

theorem r3_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && ((!vc) || vg)) && ((ve
      && vg) || (vf && vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 4. Test the goal ((a ∧ ¬c) ∧ (b ∧ ¬d)).

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && ((!vc) || vg)) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && ((!vc) || vg)) &&
      (!((va && (!vc)) && (vb && (!vd))))) = true := by
  exact ⟨true, true, false, true, true, true, false, false, by decide⟩

theorem r4_original_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && ((!vc) || vg)) &&
      (!((va && (!vc)) || (vb && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r4_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && ((!vc) || vg)) && ((va
      && (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, true, true, false, false, by decide⟩

theorem r4_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && ((!vc) || vg)) && ((ve
      && vg) || (vf && vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 5. Set the bridge premise to ((c → g) ∧ (d → h)).

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, by decide⟩

theorem r5_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && (!((va && (!vc)) && (vb && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r5_original_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && (!((va && (!vc)) || (vb && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r5_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && ((va && (!vc)) && (vb && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r5_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve && vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && ((ve && vg) || (vf && vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 6. Set the native premise to (e ∨ f).

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve || vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve || vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && (!((va && (!vc)) && (vb && (!vd))))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r6_original_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve || vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && (!((va && (!vc)) || (vb && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r6_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve || vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && ((va && (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r6_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve || vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && ((ve && vg) || (vf && vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 7. Test the goal ((a ∧ ¬c) ∨ (b ∧ ¬d)).

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve || vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) = true := by
  exact ⟨true, true, false, false, true, false, false, false, by decide⟩

theorem r7_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve || vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && (!((va && (!vc)) || (vb && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r7_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve || vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && ((va && (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r7_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) ||
      vd)) && (ve || vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) &&
      ((!vd) || vh))) && ((ve && vg) || (vf && vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 8. Remove the thought premise.

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && (ve ||
      vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) && ((!vd) || vh))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && (ve ||
      vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) && ((!vd) || vh))) &&
      (!((va && (!vc)) || (vb && (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r8_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && (ve ||
      vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) && ((!vd) || vh))) &&
      ((va && (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r8_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && (ve ||
      vf) && ((!(ve && vg)) && (!(vf && vh))) && (((!vc) || vg) && ((!vd) || vh))) &&
      ((ve && vg) || (vf && vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 9. Set the unique premise to ¬(e ∧ g).

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && (ve ||
      vf) && (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && (ve ||
      vf) && (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) && (!((va && (!vc)) ||
      (vb && (!vd))))) = true := by
  exact ⟨false, true, false, true, false, true, false, true, by decide⟩

theorem r9_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && (ve ||
      vf) && (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) && ((va && (!vc)) &&
      (vb && vd))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r9_probe2_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && (ve ||
      vf) && (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) && ((ve && vg) || (vf
      && vh))) = true := by
  exact ⟨false, true, false, true, false, true, false, true, by decide⟩

-- Round 10. Set the native premise to e.

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && ve &&
      (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && ve &&
      (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) && (!((va && (!vc)) || (vb &&
      (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r10_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && ve &&
      (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) && ((va && (!vc)) && (vb &&
      vd))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r10_probe2_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && ve &&
      (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) && ((ve && vg) || (vf &&
      vh))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, by decide⟩

-- Round 11. Test the goal (b ∧ ¬d).

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && ve &&
      (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && ve &&
      (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) && (!(vb && (!vd)))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r11_original_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && ve &&
      (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) && (!((va && (!vc)) || (vb &&
      (!vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r11_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && ve &&
      (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) && ((va && (!vc)) && (vb &&
      vd))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r11_probe2_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((((!ve) || va) && ((!vf) || vb)) && (((!vg) || vc) && ((!vh) || vd)) && ve &&
      (!(ve && vg)) && (((!vc) || vg) && ((!vd) || vh))) && ((ve && vg) || (vf &&
      vh))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb vc vd : Bool,
    (((va && (!vc)) || (vb && (!vd)))) = true := by
  exact ⟨true, false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd : Bool,
    (((va && (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, by decide⟩

theorem p2_possible : ∃ ve vf vg vh : Bool,
    ((!((ve && vg) || (vf && vh)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vd : Bool,
    (((va && (!vc)) || (vb && (!vd))) && ((va && (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, by decide⟩

theorem g_p2_possible : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vc)) || (vb && (!vd))) && (!((ve && vg) || (vf && vh)))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd ve vf vg vh : Bool,
    ((!((ve && vg) || (vf && vh))) && ((va && (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, false, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vc)) || (vb && (!vd))) && (!((ve && vg) || (vf && vh))) && ((va &&
      (!vc)) && (vb && vd))) = true := by
  exact ⟨true, true, false, true, false, false, false, false, by decide⟩

end Philosophy.Tests.Boolean.RealDistinction
