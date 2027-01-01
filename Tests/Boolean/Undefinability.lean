module

import Init

/-!
# Tarski · The undefinability of truth

What does lower-level accuracy settle about two extra codes?

One true and one false lower sentence are answered correctly throughout. D and E are distinct
padded diagonals outside that language. Undefined returns carry dormant bits. The partial-policy
test propagates a gap through negation.

## Boolean variables

* `va` — test accepts true lower sentence
* `vb` — test accepts false lower sentence
* `vc` — defined on D
* `vd` — defined on E
* `ve` — test says yes on D if defined
* `vf` — test says yes on E if defined
* `vg` — D is true if defined
* `vh` — E is true if defined

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* lower — `(a ∧ ¬b)`
* negate — `((c → (g ↔ ¬e)) ∧ (d → (h ↔ ¬f)))`
* domain — `(c ∧ d)`
* default — `((e ↔ b) ∧ (f ↔ b))`

Initial goal G — `((c ∧ g) ∧ (d ∧ h))`

* P1 (allow) — `((a ∧ ¬b) ∧ ((c ∧ d) ∧ (e ∧ ¬f)))`
* P2 (forbid) — `(c ∧ (e ↔ g))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Undefinability

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc &&
      vd) && ((ve == vb) && (vf == vb))) = true := by
  exact ⟨true, false, true, true, false, false, true, true, by decide⟩

theorem r0_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((ve == vb) && (vf == vb))) && (!((vc && vg) && (vd && vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r0_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((ve == vb) && (vf == vb))) && ((va && (!vb)) && ((vc && vd) && (ve &&
      (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r0_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((ve == vb) && (vf == vb))) && (vc && (ve == vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 1. Remove the default premise.

theorem r1_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc &&
      vd)) = true := by
  exact ⟨true, false, true, true, true, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd)) && (!((vc && vg) && (vd && vh)))) = true := by
  exact ⟨true, false, true, true, true, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd)) && ((va && (!vb)) && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, false, true, true, true, false, false, true, by decide⟩

theorem r1_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd)) && (vc && (ve == vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 2. Set the default premise to (e ↔ f).

theorem r2_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc &&
      vd) && (ve == vf)) = true := by
  exact ⟨true, false, true, true, true, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && (ve == vf)) && (!((vc && vg) && (vd && vh)))) = true := by
  exact ⟨true, false, true, true, true, true, false, false, by decide⟩

theorem r2_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && (ve == vf)) && ((va && (!vb)) && ((vc && vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r2_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && (ve == vf)) && (vc && (ve == vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 3. Test the goal ((c ∧ d) ∧ (g ↔ h)).

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc &&
      vd) && (ve == vf)) = true := by
  exact ⟨true, false, true, true, true, true, false, false, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && (ve == vf)) && (!((vc && vd) && (vg == vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r3_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && (ve == vf)) && (!((vc && vg) && (vd && vh)))) = true := by
  exact ⟨true, false, true, true, true, true, false, false, by decide⟩

theorem r3_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && (ve == vf)) && ((va && (!vb)) && ((vc && vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r3_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && (ve == vf)) && (vc && (ve == vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 4. Set the default premise to ((c ∧ d) → (e ↔ ¬f)).

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc &&
      vd) && ((!(vc && vd)) || (ve == (!vf)))) = true := by
  exact ⟨true, false, true, true, false, true, true, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((!(vc && vd)) || (ve == (!vf)))) && (!((vc && vd) && (vg == vh)))) = true := by
  exact ⟨true, false, true, true, false, true, true, false, by decide⟩

theorem r4_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((!(vc && vd)) || (ve == (!vf)))) && (!((vc && vg) && (vd && vh)))) = true := by
  exact ⟨true, false, true, true, false, true, true, false, by decide⟩

theorem r4_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((!(vc && vd)) || (ve == (!vf)))) && ((va && (!vb)) && ((vc && vd) &&
      (ve && (!vf))))) = true := by
  exact ⟨true, false, true, true, true, false, false, true, by decide⟩

theorem r4_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((!(vc && vd)) || (ve == (!vf)))) && (vc && (ve == vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 5. Test the goal ((c ∧ d) ∧ ¬(g ↔ h)).

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc &&
      vd) && ((!(vc && vd)) || (ve == (!vf)))) = true := by
  exact ⟨true, false, true, true, false, true, true, false, by decide⟩

theorem r5_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((!(vc && vd)) || (ve == (!vf)))) && (!((vc && vd) && (!(vg == vh))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r5_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((!(vc && vd)) || (ve == (!vf)))) && (!((vc && vg) && (vd && vh)))) = true := by
  exact ⟨true, false, true, true, false, true, true, false, by decide⟩

theorem r5_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((!(vc && vd)) || (ve == (!vf)))) && ((va && (!vb)) && ((vc && vd) &&
      (ve && (!vf))))) = true := by
  exact ⟨true, false, true, true, true, false, false, true, by decide⟩

theorem r5_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      && vd) && ((!(vc && vd)) || (ve == (!vf)))) && (vc && (ve == vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 6. Set the domain premise to (c ∨ d).

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc ||
      vd) && ((!(vc && vd)) || (ve == (!vf)))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!(vc && vd)) || (ve == (!vf)))) && (!((vc && vd) && (!(vg == vh))))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

theorem r6_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!(vc && vd)) || (ve == (!vf)))) && (!((vc && vg) && (vd && vh)))) = true := by
  exact ⟨true, false, true, false, true, false, false, false, by decide⟩

theorem r6_probe1_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!(vc && vd)) || (ve == (!vf)))) && ((va && (!vb)) && ((vc && vd) &&
      (ve && (!vf))))) = true := by
  exact ⟨true, false, true, true, true, false, false, true, by decide⟩

theorem r6_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!(vc && vd)) || (ve == (!vf)))) && (vc && (ve == vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 7. Set the default premise to ((c → (e ↔ b)) ∧ (d → (f ↔ b))).

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc ||
      vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && (!((vc && vd) &&
      (!(vg == vh))))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r7_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && (!((vc && vg) &&
      (vd && vh)))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r7_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && ((va && (!vb)) &&
      ((vc && vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && (vc && (ve ==
      vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 8. Test the goal ((c ∧ g) ∧ (d ∧ h)).

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc ||
      vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && (!((vc && vg) &&
      (vd && vh)))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r8_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && ((va && (!vb)) &&
      ((vc && vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && (vc && (ve ==
      vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 9. Test the goal ((c → g) ∧ (d → h)).

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc ||
      vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r9_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && (!(((!vc) || vg)
      && ((!vd) || vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r9_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && (!((vc && vg) &&
      (vd && vh)))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r9_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && ((va && (!vb)) &&
      ((vc && vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && (((!vc) || (ve == vb)) && ((!vd) || (vf == vb)))) && (vc && (ve ==
      vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 10. Set the default premise to (c → (e ↔ b)).

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc ||
      vd) && ((!vc) || (ve == vb))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!vc) || (ve == vb))) && (!(((!vc) || vg) && ((!vd) || vh)))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, by decide⟩

theorem r10_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!vc) || (ve == vb))) && (!((vc && vg) && (vd && vh)))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, by decide⟩

theorem r10_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!vc) || (ve == vb))) && ((va && (!vb)) && ((vc && vd) && (ve &&
      (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!vc) || (ve == vb))) && (vc && (ve == vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 11. Set the uniform premise to ((c ∧ d) → (e ↔ f)).

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc ||
      vd) && ((!vc) || (ve == vb)) && ((!(vc && vd)) || (ve == vf))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!vc) || (ve == vb)) && ((!(vc && vd)) || (ve == vf))) && (!(((!vc)
      || vg) && ((!vd) || vh)))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, by decide⟩

theorem r11_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!vc) || (ve == vb)) && ((!(vc && vd)) || (ve == vf))) && (!((vc &&
      vg) && (vd && vh)))) = true := by
  exact ⟨true, false, false, true, false, true, false, false, by decide⟩

theorem r11_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!vc) || (ve == vb)) && ((!(vc && vd)) || (ve == vf))) && ((va &&
      (!vb)) && ((vc && vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && (vc
      || vd) && ((!vc) || (ve == vb)) && ((!(vc && vd)) || (ve == vf))) && (vc && (ve
      == vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 12. Set the domain premise to c.

theorem r12_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && vc &&
      ((!vc) || (ve == vb)) && ((!(vc && vd)) || (ve == vf))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r12_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && vc &&
      ((!vc) || (ve == vb)) && ((!(vc && vd)) || (ve == vf))) && (!(((!vc) || vg) &&
      ((!vd) || vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r12_original_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && vc &&
      ((!vc) || (ve == vb)) && ((!(vc && vd)) || (ve == vf))) && (!((vc && vg) && (vd
      && vh)))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r12_probe1_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && vc &&
      ((!vc) || (ve == vb)) && ((!(vc && vd)) || (ve == vf))) && ((va && (!vb)) &&
      ((vc && vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r12_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((va && (!vb)) && (((!vc) || (vg == (!ve))) && ((!vd) || (vh == (!vf)))) && vc &&
      ((!vc) || (ve == vb)) && ((!(vc && vd)) || (ve == vf))) && (vc && (ve == vg))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vc vd vg vh : Bool,
    (((vc && vg) && (vd && vh))) = true := by
  exact ⟨true, true, true, true, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd ve vf : Bool,
    (((va && (!vb)) && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, false, true, true, true, false, by decide⟩

theorem p2_possible : ∃ vc ve vg : Bool,
    ((!(vc && (ve == vg)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vc vd ve vf vg vh : Bool,
    (((vc && vg) && (vd && vh)) && ((va && (!vb)) && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, false, true, true, true, false, true, true, by decide⟩

theorem g_p2_possible : ∃ vc vd ve vg vh : Bool,
    (((vc && vg) && (vd && vh)) && (!(vc && (ve == vg)))) = true := by
  exact ⟨true, true, false, true, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd ve vf vg : Bool,
    ((!(vc && (ve == vg))) && ((va && (!vb)) && ((vc && vd) && (ve && (!vf))))) = true := by
  exact ⟨true, false, true, true, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vc vd ve vf vg vh : Bool) :
    (((vc && vg) && (vd && vh)) && (!(vc && (ve == vg))) && ((va && (!vb)) && ((vc &&
      vd) && (ve && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

end Philosophy.Tests.Boolean.Undefinability
