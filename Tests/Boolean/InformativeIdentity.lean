module

import Init

/-!
# Frege · Informative identity

Can the familiar guise and the accepted guise come apart?

Three conditional presentations refer to the same Venus proposition. Acceptance records truth
across the prior, even for an unfamiliar form. The direct report ranges only over these three
guises.

## Boolean variables

* `vr` — morning-to-morning accepted
* `vf` — reflexive form familiar
* `va` — morning-to-evening accepted
* `vm` — morning-to-evening familiar
* `vb` — evening-to-morning accepted
* `vn` — evening-to-morning familiar
* `vd` — direct report succeeds

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* prior — `(r ∧ (¬a ∧ ¬b))`
* stock — `¬n`
* report — `(d ↔ (r ∨ (a ∨ b)))`

Initial goal G — `d`

* P1 (forbid) — `(d ∧ ¬((r ∧ f) ∨ ((a ∧ m) ∨ (b ∧ n))))`
* P2 (allow) — `(d ∧ (m ∧ ¬a))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.InformativeIdentity

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vr va vb vn vd : Bool,
    ((vr && ((!va) && (!vb))) && (!vn) && (vd == (vr || (va || vb)))) = true := by
  exact ⟨true, false, false, false, true, by decide⟩

theorem r0_conclusion_excluded (vr va vb vn vd : Bool) :
    (((vr && ((!va) && (!vb))) && (!vn) && (vd == (vr || (va || vb)))) && (!vd)) = false := by
  first
  | grind
  | (revert vr va vb vn vd; decide +kernel)

theorem r0_probe1_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && (!vn) && (vd == (vr || (va || vb)))) && (vd &&
      (!((vr && vf) || ((va && vm) || (vb && vn)))))) = true := by
  exact ⟨true, false, false, false, false, false, true, by decide⟩

theorem r0_probe2_witness : ∃ vr va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && (!vn) && (vd == (vr || (va || vb)))) && (vd && (vm
      && (!va)))) = true := by
  exact ⟨true, false, true, false, false, true, by decide⟩

-- Round 1. Set the stock premise to (¬f ∧ ¬n).

theorem r1_premises_witness : ∃ vr vf va vb vn vd : Bool,
    ((vr && ((!va) && (!vb))) && ((!vf) && (!vn)) && (vd == (vr || (va || vb)))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r1_conclusion_excluded (vr vf va vb vn vd : Bool) :
    (((vr && ((!va) && (!vb))) && ((!vf) && (!vn)) && (vd == (vr || (va || vb)))) &&
      (!vd)) = false := by
  first
  | grind
  | (revert vr vf va vb vn vd; decide +kernel)

theorem r1_probe1_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && ((!vf) && (!vn)) && (vd == (vr || (va || vb)))) &&
      (vd && (!((vr && vf) || ((va && vm) || (vb && vn)))))) = true := by
  exact ⟨true, false, false, false, false, false, true, by decide⟩

theorem r1_probe2_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && ((!vf) && (!vn)) && (vd == (vr || (va || vb)))) &&
      (vd && (vm && (!va)))) = true := by
  exact ⟨true, false, false, true, false, false, true, by decide⟩

-- Round 2. Set the report premise to (d ↔ ((r ∨ (a ∨ b)) ∧ (f ∨ (m ∨ n)))).

theorem r2_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && (!vb))) && ((!vf) && (!vn)) && (vd == ((vr || (va || vb)) && (vf
      || (vm || vn))))) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && ((!vf) && (!vn)) && (vd == ((vr || (va || vb)) &&
      (vf || (vm || vn))))) && (!vd)) = true := by
  exact ⟨true, false, false, false, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && ((!vf) && (!vn)) && (vd == ((vr || (va || vb)) &&
      (vf || (vm || vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb && vn)))))) = true := by
  exact ⟨true, false, false, true, false, false, true, by decide⟩

theorem r2_probe2_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && ((!vf) && (!vn)) && (vd == ((vr || (va || vb)) &&
      (vf || (vm || vn))))) && (vd && (vm && (!va)))) = true := by
  exact ⟨true, false, false, true, false, false, true, by decide⟩

-- Round 3. Set the stock premise to (¬f ∧ (m ∧ ¬n)).

theorem r3_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr || (va ||
      vb)) && (vf || (vm || vn))))) = true := by
  exact ⟨true, false, false, true, false, false, true, by decide⟩

theorem r3_conclusion_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr || (va ||
      vb)) && (vf || (vm || vn))))) && (!vd)) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r3_probe1_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr || (va ||
      vb)) && (vf || (vm || vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb &&
      vn)))))) = true := by
  exact ⟨true, false, false, true, false, false, true, by decide⟩

theorem r3_probe2_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr || (va ||
      vb)) && (vf || (vm || vn))))) && (vd && (vm && (!va)))) = true := by
  exact ⟨true, false, false, true, false, false, true, by decide⟩

-- Round 4. Set the report premise to (d ↔ ((r ∧ f) ∨ ((a ∧ m) ∨ (b ∧ n)))).

theorem r4_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn))))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn))))) && (!vd)) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r4_probe1_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb &&
      vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r4_probe2_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn))))) && (vd && (vm && (!va)))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

-- Round 5. Test the goal ¬d.

theorem r5_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn))))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r5_conclusion_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn))))) && (!(!vd))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r5_original_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn))))) && (!vd)) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem r5_probe1_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb &&
      vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r5_probe2_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn))))) && (vd && (vm && (!va)))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

-- Round 6. Set the prior premise to (r ∧ (a ∧ ¬b)).

theorem r6_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && (va && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) = true := by
  exact ⟨true, false, true, true, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && (va && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (!(!vd))) = true := by
  exact ⟨true, false, true, true, false, false, true, by decide⟩

theorem r6_original_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && (va && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (!vd)) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r6_probe1_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && (va && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb &&
      vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r6_probe2_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && (va && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (vd && (vm && (!va)))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

-- Round 7. Test the goal (d ∧ ¬b).

theorem r7_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && (va && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) = true := by
  exact ⟨true, false, true, true, false, false, true, by decide⟩

theorem r7_conclusion_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && (va && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (!(vd && (!vb)))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r7_original_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && (va && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (!vd)) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r7_probe1_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && (va && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb &&
      vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r7_probe2_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && (va && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (vd && (vm && (!va)))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

-- Round 8. Set the prior premise to (r ∧ (¬a ∧ b)).

theorem r8_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && vb)) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (!(vd && (!vb)))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r8_original_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (!vd)) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r8_probe1_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb &&
      vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r8_probe2_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (vd && (vm && (!va)))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

-- Round 9. Test the goal ¬d.

theorem r9_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && vb)) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r9_conclusion_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (!(!vd))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r9_original_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (!vd)) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r9_probe1_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb &&
      vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r9_probe2_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) || ((va
      && vm) || (vb && vn))))) && (vd && (vm && (!va)))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

-- Round 10. Set the stock premise to (¬f ∧ m).

theorem r10_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && vb)) && ((!vf) && vm) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && ((!vf) && vm) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) && (!(!vd))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

theorem r10_original_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && ((!vf) && vm) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) && (!vd)) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r10_probe1_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && ((!vf) && vm) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb && vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r10_probe2_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && ((!vf) && vm) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) && (vd && (vm && (!va)))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

-- Round 11. Test the goal (d ↔ n).

theorem r11_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && vb)) && ((!vf) && vm) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r11_conclusion_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && ((!vf) && vm) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) && (!(vd == vn))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r11_original_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && ((!vf) && vm) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) && (!vd)) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r11_probe1_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && ((!vf) && vm) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb && vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r11_probe2_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && ((!vf) && vm) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) && (vd && (vm && (!va)))) = true := by
  exact ⟨true, false, false, true, true, true, true, by decide⟩

-- Round 12. Set the stock premise to m.

theorem r12_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && vb)) && vm && (vd == ((vr && vf) || ((va && vm) || (vb &&
      vn))))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && vm && (vd == ((vr && vf) || ((va && vm) || (vb &&
      vn))))) && (!(vd == vn))) = true := by
  exact ⟨true, true, false, true, true, false, true, by decide⟩

theorem r12_original_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && vm && (vd == ((vr && vf) || ((va && vm) || (vb &&
      vn))))) && (!vd)) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r12_probe1_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && vm && (vd == ((vr && vf) || ((va && vm) || (vb &&
      vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb && vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r12_probe2_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && vm && (vd == ((vr && vf) || ((va && vm) || (vb &&
      vn))))) && (vd && (vm && (!va)))) = true := by
  exact ⟨true, true, false, true, true, false, true, by decide⟩

-- Round 13. Test the goal (d ↔ (n ∨ f)).

theorem r13_premises_witness : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && vb)) && vm && (vd == ((vr && vf) || ((va && vm) || (vb &&
      vn))))) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r13_conclusion_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && vm && (vd == ((vr && vf) || ((va && vm) || (vb &&
      vn))))) && (!(vd == (vn || vf)))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r13_original_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && vm && (vd == ((vr && vf) || ((va && vm) || (vb &&
      vn))))) && (!vd)) = true := by
  exact ⟨true, false, false, true, true, false, false, by decide⟩

theorem r13_probe1_excluded (vr vf va vm vb vn vd : Bool) :
    (((vr && ((!va) && vb)) && vm && (vd == ((vr && vf) || ((va && vm) || (vb &&
      vn))))) && (vd && (!((vr && vf) || ((va && vm) || (vb && vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem r13_probe2_witness : ∃ vr vf va vm vb vn vd : Bool,
    (((vr && ((!va) && vb)) && vm && (vd == ((vr && vf) || ((va && vm) || (vb &&
      vn))))) && (vd && (vm && (!va)))) = true := by
  exact ⟨true, true, false, true, true, false, true, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vd : Bool,
    (vd) = true := by
  exact ⟨true, by decide⟩

theorem p1_possible : ∃ vr vf va vm vb vn vd : Bool,
    ((!(vd && (!((vr && vf) || ((va && vm) || (vb && vn))))))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem p2_for_p2_possible : ∃ va vm vd : Bool,
    ((vd && (vm && (!va)))) = true := by
  exact ⟨false, true, true, by decide⟩

theorem g_p1_possible : ∃ vr vf va vm vb vn vd : Bool,
    (vd && (!(vd && (!((vr && vf) || ((va && vm) || (vb && vn))))))) = true := by
  exact ⟨true, true, false, false, false, false, true, by decide⟩

theorem g_p2_for_p2_possible : ∃ va vm vd : Bool,
    (vd && (vd && (vm && (!va)))) = true := by
  exact ⟨false, true, true, by decide⟩

theorem p1_p2_for_p2_possible : ∃ vr vf va vm vb vn vd : Bool,
    ((!(vd && (!((vr && vf) || ((va && vm) || (vb && vn)))))) && (vd && (vm &&
      (!va)))) = true := by
  exact ⟨true, true, false, true, false, false, true, by decide⟩

theorem g_p1_p2_for_p2_possible : ∃ vr vf va vm vb vn vd : Bool,
    (vd && (!(vd && (!((vr && vf) || ((va && vm) || (vb && vn)))))) && (vd && (vm &&
      (!va)))) = true := by
  exact ⟨true, true, false, true, false, false, true, by decide⟩

-- Combined premises using round 4 as the reference. Test G and the raw probe patterns.
-- prior — (r ∧ (¬a ∧ ¬b))
-- stock — f ∧ ¬n
-- report — (d ↔ ((r ∧ f) ∨ ((a ∧ m) ∨ (b ∧ n))))

theorem combined_possible : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && (!vb))) && (vf && (!vn)) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn))))) = true := by
  exact ⟨true, true, false, false, false, false, true, by decide⟩

theorem combined_failure_impossible (vr vf va vm vb vn vd : Bool) :
    ((vr && ((!va) && (!vb))) && (vf && (!vn)) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn)))) && (!vd)) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem combined_p1_impossible (vr vf va vm vb vn vd : Bool) :
    ((vr && ((!va) && (!vb))) && (vf && (!vn)) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn)))) && (vd && (!((vr && vf) || ((va && vm) || (vb && vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem combined_p2_possible : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && (!vb))) && (vf && (!vn)) && (vd == ((vr && vf) || ((va && vm) ||
      (vb && vn)))) && (vd && (vm && (!va)))) = true := by
  exact ⟨true, true, false, true, false, false, true, by decide⟩

-- Reversion 1. Restore stock to (¬f ∧ (m ∧ ¬n)). Keep the other combined premises.

theorem revert1_possible : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn))))) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem revert1_failure_possible : ∃ vr vf va vm vb vn vd : Bool,
    ((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn)))) && (!vd)) = true := by
  exact ⟨true, false, false, true, false, false, false, by decide⟩

theorem revert1_p1_impossible (vr vf va vm vb vn vd : Bool) :
    ((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn)))) && (vd && (!((vr && vf) || ((va && vm) || (vb &&
      vn)))))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

theorem revert1_p2_impossible (vr vf va vm vb vn vd : Bool) :
    ((vr && ((!va) && (!vb))) && ((!vf) && (vm && (!vn))) && (vd == ((vr && vf) ||
      ((va && vm) || (vb && vn)))) && (vd && (vm && (!va)))) = false := by
  first
  | grind
  | (revert vr vf va vm vb vn vd; decide +kernel)

end Philosophy.Tests.Boolean.InformativeIdentity
