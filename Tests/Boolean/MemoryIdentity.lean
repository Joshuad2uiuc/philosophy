module

import Init

/-!
# Locke and Reid · Memory and personal identity

Can a provenance check disambiguate two apparent childhood memories?

Two distinct contemporaries L and R report the same boy’s punishment. Independent records may
trace either report to the event or to rehearsal. Each identity claim is assessed against the
boy. No general theory of memory is assumed.

## Boolean variables

* `va` — L reports recall
* `vb` — R reports recall
* `vc` — L has documented event trace
* `vd` — R has documented event trace
* `ve` — L rehearsed supplied details
* `vf` — R rehearsed supplied details
* `vg` — L is the boy grown up
* `vh` — R is the boy grown up
* `vi` — evidence suggests L witnessed another child

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* reports — `(a ∧ b)`
* time — `¬(g ∧ h)`
* evidence — `(c ∧ ¬d)`

Initial goal G — `(g ∧ ¬h)`

* P1 (allow) — `((a ∧ b) ∧ ((c ∧ ¬e) ∧ (¬g ∧ ¬h)))`
* P2 (forbid) — `(g ∧ h)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.MemoryIdentity

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc && (!vd))) = true := by
  exact ⟨true, true, true, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc && (!vd))) && (!(vg && (!vh)))) = true := by
  exact ⟨true, true, true, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd ve vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc && (!vd))) && ((va && vb) && ((vc && (!ve))
      && ((!vg) && (!vh))))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r0_probe2_excluded (va vb vc vd vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd))) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh; decide +kernel)

-- Round 1. Set the source premise to ((a ∧ c) → g).

theorem r1_premises_witness : ∃ va vb vc vd vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc && (!vd)) && ((!(va && vc)) || vg)) = true := by
  exact ⟨true, true, true, false, true, false, by decide⟩

theorem r1_conclusion_excluded (va vb vc vd vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && ((!(va && vc)) || vg)) && (!(vg
      && (!vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh; decide +kernel)

theorem r1_probe1_excluded (va vb vc vd ve vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && ((!(va && vc)) || vg)) && ((va
      && vb) && ((vc && (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vg vh; decide +kernel)

theorem r1_probe2_excluded (va vb vc vd vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && ((!(va && vc)) || vg)) && (vg &&
      vh)) = false := by
  first
  | grind
  | (revert va vb vc vd vg vh; decide +kernel)

-- Round 2. Set the source premise to ((((a ∧ c) ∧ ¬e) → g) ∧ (((b ∧ d) ∧ ¬f) → h)).

theorem r2_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh))) = true := by
  exact ⟨true, true, true, false, true, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) ||
      vg) && ((!((vb && vd) && (!vf))) || vh))) && (!(vg && (!vh)))) = true := by
  exact ⟨true, true, true, false, true, false, false, false, by decide⟩

theorem r2_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) ||
      vg) && ((!((vb && vd) && (!vf))) || vh))) && ((va && vb) && ((vc && (!ve)) &&
      ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r2_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) ||
      vg) && ((!((vb && vd) && (!vf))) || vh))) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 3. Set the coaching premise to f.

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && vf) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) ||
      vg) && ((!((vb && vd) && (!vf))) || vh)) && vf) && (!(vg && (!vh)))) = true := by
  exact ⟨true, true, true, false, true, true, false, false, by decide⟩

theorem r3_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) ||
      vg) && ((!((vb && vd) && (!vf))) || vh)) && vf) && ((va && vb) && ((vc && (!ve))
      && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r3_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) ||
      vg) && ((!((vb && vd) && (!vf))) || vh)) && vf) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 4. Set the coaching premise to (¬e ∧ f).

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && ((!ve) && vf)) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) ||
      vg) && ((!((vb && vd) && (!vf))) || vh)) && ((!ve) && vf)) && (!(vg && (!vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r4_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) ||
      vg) && ((!((vb && vd) && (!vf))) || vh)) && ((!ve) && vf)) && ((va && vb) &&
      ((vc && (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r4_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && (!vd)) && (((!((va && vc) && (!ve))) ||
      vg) && ((!((vb && vd) && (!vf))) || vh)) && ((!ve) && vf)) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 5. Set the evidence premise to (c ∧ d).

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg) &&
      ((!((vb && vd) && (!vf))) || vh)) && ((!ve) && vf)) = true := by
  exact ⟨true, true, true, true, false, true, true, false, by decide⟩

theorem r5_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && ((!ve) && vf)) && (!(vg && (!vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r5_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && ((!ve) && vf)) && ((va && vb) && ((vc &&
      (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r5_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && ((!ve) && vf)) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 6. Set the coaching premise to ¬( ¬e ∧ ¬f ).

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg) &&
      ((!((vb && vd) && (!vf))) || vh)) && (!((!ve) && (!vf)))) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!((!ve) && (!vf)))) && (!(vg &&
      (!vh)))) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r6_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!((!ve) && (!vf)))) && ((va && vb) &&
      ((vc && (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r6_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!((!ve) && (!vf)))) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 7. Test the goal (g ∨ h).

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg) &&
      ((!((vb && vd) && (!vf))) || vh)) && (!((!ve) && (!vf)))) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!((!ve) && (!vf)))) && (!(vg || vh))) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r7_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!((!ve) && (!vf)))) && (!(vg &&
      (!vh)))) = true := by
  exact ⟨true, true, true, true, true, true, false, false, by decide⟩

theorem r7_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!((!ve) && (!vf)))) && ((va && vb) &&
      ((vc && (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!((!ve) && (!vf)))) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 8. Set the coaching premise to ¬(e ↔ f).

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg) &&
      ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf))) = true := by
  exact ⟨true, true, true, true, false, true, true, false, by decide⟩

theorem r8_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf))) && (!(vg || vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r8_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf))) && (!(vg && (!vh)))) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

theorem r8_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf))) && ((va && vb) && ((vc &&
      (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc && vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf))) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 9. Set the evidence premise to (c ∨ d).

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg) &&
      ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf))) = true := by
  exact ⟨true, true, true, false, true, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf))) && (!(vg || vh))) = true := by
  exact ⟨true, true, true, false, true, false, false, false, by decide⟩

theorem r9_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf))) && (!(vg && (!vh)))) = true := by
  exact ⟨true, true, true, false, true, false, false, false, by decide⟩

theorem r9_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf))) && ((va && vb) && ((vc &&
      (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf))) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 10. Set the alignment premise to ((e → d) ∧ (f → c)).

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg) &&
      ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) && ((!vf)
      || vc))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) &&
      ((!vf) || vc))) && (!(vg || vh))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r10_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) &&
      ((!vf) || vc))) && (!(vg && (!vh)))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r10_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) &&
      ((!vf) || vc))) && ((va && vb) && ((vc && (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) &&
      ((!vf) || vc))) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 11. Test the goal (g ∧ ¬h).

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg) &&
      ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) && ((!vf)
      || vc))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) &&
      ((!vf) || vc))) && (!(vg && (!vh)))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r11_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) &&
      ((!vf) || vc))) && ((va && vb) && ((vc && (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) &&
      ((!vf) || vc))) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 12. Set the record premise to f.

theorem r12_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg) &&
      ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) && ((!vf)
      || vc)) && vf) = true := by
  exact ⟨true, true, true, false, false, true, true, false, by decide⟩

theorem r12_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) &&
      ((!vf) || vc)) && vf) && (!(vg && (!vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r12_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) &&
      ((!vf) || vc)) && vf) && ((va && vb) && ((vc && (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r12_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!((va && vc) && (!ve))) || vg)
      && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve) || vd) &&
      ((!vf) || vc)) && vf) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 13. Set the source premise to (((((a ∧ c) ∧ ¬e) ∧ ¬i) → g) ∧ (((b ∧ d) ∧ ¬f) → h)).

theorem r13_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf) = true := by
  exact ⟨true, true, true, false, false, true, true, false, false, by decide⟩

theorem r13_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf) && (!(vg && (!vh)))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, true, by decide⟩

theorem r13_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf) && ((va && vb) && ((vc && (!ve)) && ((!vg) &&
      (!vh))))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, true, by decide⟩

theorem r13_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 14. Set the observer premise to i.

theorem r14_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf && vi) = true := by
  exact ⟨true, true, true, false, false, true, false, false, true, by decide⟩

theorem r14_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf && vi) && (!(vg && (!vh)))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, true, by decide⟩

theorem r14_probe1_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf && vi) && ((va && vb) && ((vc && (!ve)) && ((!vg)
      && (!vh))))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, true, by decide⟩

theorem r14_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf && vi) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 15. Set the observer premise to ¬i.

theorem r15_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf && (!vi)) = true := by
  exact ⟨true, true, true, false, false, true, true, false, false, by decide⟩

theorem r15_conclusion_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf && (!vi)) && (!(vg && (!vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r15_probe1_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf && (!vi)) && ((va && vb) && ((vc && (!ve)) &&
      ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r15_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    (((va && vb) && (!(vg && vh)) && (vc || vd) && (((!(((va && vc) && (!ve)) &&
      (!vi))) || vg) && ((!((vb && vd) && (!vf))) || vh)) && (!(ve == vf)) && (((!ve)
      || vd) && ((!vf) || vc)) && vf && (!vi)) && (vg && vh)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vg vh : Bool,
    ((vg && (!vh))) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc ve vg vh : Bool,
    (((va && vb) && ((vc && (!ve)) && ((!vg) && (!vh))))) = true := by
  exact ⟨true, true, true, false, false, false, by decide⟩

theorem p2_possible : ∃ vg vh : Bool,
    ((!(vg && vh))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vc ve vg vh : Bool) :
    ((vg && (!vh)) && ((va && vb) && ((vc && (!ve)) && ((!vg) && (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc ve vg vh; decide +kernel)

theorem g_p2_possible : ∃ vg vh : Bool,
    ((vg && (!vh)) && (!(vg && vh))) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc ve vg vh : Bool,
    ((!(vg && vh)) && ((va && vb) && ((vc && (!ve)) && ((!vg) && (!vh))))) = true := by
  exact ⟨true, true, true, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vc ve vg vh : Bool) :
    ((vg && (!vh)) && (!(vg && vh)) && ((va && vb) && ((vc && (!ve)) && ((!vg) &&
      (!vh))))) = false := by
  first
  | grind
  | (revert va vb vc ve vg vh; decide +kernel)

end Philosophy.Tests.Boolean.MemoryIdentity
