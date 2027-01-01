module

import Init

/-!
# Plutarch and Hobbes · The Ship of Theseus

Can an impartial repair rule lose the ship twice?

Two counterfactual orders share distinct old and new endpoint identities. Each mixed layout can
bear either endpoint label or an outside identity that may differ by route. The two middle
stages never coexist. Equality here is strict, with no claim about partial sameness.

## Boolean variables

* `va` — left-first middle is old
* `vb` — left-first middle is new
* `vc` — right-first middle is old
* `vd` — right-first middle is new
* `ve` — the middle stages have equal identities
* `vf` — left slot removed under continuous service
* `vg` — right slot removed under continuous service

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* distinct — `¬(a ∧ b) ∧ ¬(c ∧ d)`
* equality — `e → ((a ↔ c) ∧ (b ↔ d))`
* shared — `((a ∧ c) ∨ (b ∧ d)) → e`
* impartial — `e`

Initial goal G — `(a ∧ c) ∨ (b ∧ d)`

* P1 (allow) — `(e ∧ (f ∧ g)) ∧ (¬(a ∨ b) ∧ ¬(c ∨ d))`
* P2 (forbid) — `e ∧ (a ∧ d)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ShipOfTheseus

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd ve : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve) && (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨false, false, false, false, true, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve) && ((ve && (vf && vg)) && ((!(va ||
      vb)) && (!(vc || vd))))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r0_probe2_excluded (va vb vc vd ve : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve) && (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve; decide +kernel)

-- Round 1. Set the practice premise to f ∧ g.

theorem r1_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg)) && (!((va && vc) ||
      (vb && vd)))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg)) && ((ve && (vf &&
      vg)) && ((!(va || vb)) && (!(vc || vd))))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r1_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg)) && (ve && (va &&
      vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 2. Test the goal (a ↔ c) ∧ (b ↔ d).

theorem r2_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg)) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r2_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg)) && (!((va == vc) &&
      (vb == vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r2_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg)) && (!((va && vc) ||
      (vb && vd)))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg)) && ((ve && (vf &&
      vg)) && ((!(va || vb)) && (!(vc || vd))))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem r2_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg)) && (ve && (va &&
      vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 3. Set the continuity premise to f → a.

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg) && ((!vf) || va)) = true := by
  exact ⟨true, false, true, false, true, true, true, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg) && ((!vf) || va)) &&
      (!((va == vc) && (vb == vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r3_original_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg) && ((!vf) || va)) &&
      (!((va && vc) || (vb && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r3_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg) && ((!vf) || va)) &&
      ((ve && (vf && vg)) && ((!(va || vb)) && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r3_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg) && ((!vf) || va)) &&
      (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 4. Test the goal a ∧ c.

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg) && ((!vf) || va)) = true := by
  exact ⟨true, false, true, false, true, true, true, by decide⟩

theorem r4_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg) && ((!vf) || va)) &&
      (!(va && vc))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r4_original_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg) && ((!vf) || va)) &&
      (!((va && vc) || (vb && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r4_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg) && ((!vf) || va)) &&
      ((ve && (vf && vg)) && ((!(va || vb)) && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r4_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf && vg) && ((!vf) || va)) &&
      (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 5. Set the practice premise to f ∨ g.

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf || vg) && ((!vf) || va)) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf || vg) && ((!vf) || va)) &&
      (!(va && vc))) = true := by
  exact ⟨false, false, false, false, true, false, true, by decide⟩

theorem r5_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf || vg) && ((!vf) || va)) &&
      (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨false, false, false, false, true, false, true, by decide⟩

theorem r5_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf || vg) && ((!vf) || va)) &&
      ((ve && (vf && vg)) && ((!(va || vb)) && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r5_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf || vg) && ((!vf) || va)) &&
      (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 6. Set the continuity premise to (f → a) ∧ (g → c).

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf || vg) && (((!vf) || va) &&
      ((!vg) || vc))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r6_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf || vg) && (((!vf) || va) &&
      ((!vg) || vc))) && (!(va && vc))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r6_original_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf || vg) && (((!vf) || va) &&
      ((!vg) || vc))) && (!((va && vc) || (vb && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r6_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf || vg) && (((!vf) || va) &&
      ((!vg) || vc))) && ((ve && (vf && vg)) && ((!(va || vb)) && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r6_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && ve && (vf || vg) && (((!vf) || va) &&
      ((!vg) || vc))) && (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 7. Remove the impartial premise.

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc))) = true := by
  exact ⟨true, false, false, false, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc))) && (!(va && vc))) = true := by
  exact ⟨true, false, false, false, false, true, false, by decide⟩

theorem r7_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc))) && (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨true, false, false, false, false, true, false, by decide⟩

theorem r7_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc))) && ((ve && (vf && vg)) && ((!(va || vb)) && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r7_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc))) && (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 8. Set the minimum premise to (a ∨ b) ∧ (c ∨ d).

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd))) = true := by
  exact ⟨true, false, false, true, false, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd))) && (!(va && vc))) = true := by
  exact ⟨true, false, false, true, false, true, false, by decide⟩

theorem r8_original_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd))) && (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨true, false, false, true, false, true, false, by decide⟩

theorem r8_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd))) && ((ve && (vf && vg)) && ((!(va || vb))
      && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r8_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd))) && (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 9. Test the goal (a ∧ c) ∨ (b ∧ d).

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd))) = true := by
  exact ⟨true, false, false, true, false, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd))) && (!((va && vc) || (vb && vd)))) = true := by
  exact ⟨true, false, false, true, false, true, false, by decide⟩

theorem r9_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd))) && ((ve && (vf && vg)) && ((!(va || vb))
      && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r9_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd))) && (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 10. Set the exchange premise to a ↔ c.

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd)) && (va == vc)) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd)) && (va == vc)) && (!((va && vc) || (vb &&
      vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r10_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd)) && (va == vc)) && ((ve && (vf && vg)) &&
      ((!(va || vb)) && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r10_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && (((!vf) || va) && ((!vg)
      || vc)) && ((va || vb) && (vc || vd)) && (va == vc)) && (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 11. Remove the continuity premise.

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && ((va || vb) && (vc ||
      vd)) && (va == vc)) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r11_conclusion_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && ((va || vb) && (vc ||
      vd)) && (va == vc)) && (!((va && vc) || (vb && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r11_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && ((va || vb) && (vc ||
      vd)) && (va == vc)) && ((ve && (vf && vg)) && ((!(va || vb)) && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && ((va || vb) && (vc ||
      vd)) && (va == vc)) && (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Round 12. Test the goal a ∧ c.

theorem r12_premises_witness : ∃ va vb vc vd ve vf vg : Bool,
    (((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && ((va || vb) && (vc ||
      vd)) && (va == vc)) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vc vd ve vf vg : Bool,
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && ((va || vb) && (vc ||
      vd)) && (va == vc)) && (!(va && vc))) = true := by
  exact ⟨false, true, false, true, true, true, false, by decide⟩

theorem r12_original_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && ((va || vb) && (vc ||
      vd)) && (va == vc)) && (!((va && vc) || (vb && vd)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r12_probe1_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && ((va || vb) && (vc ||
      vd)) && (va == vc)) && ((ve && (vf && vg)) && ((!(va || vb)) && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem r12_probe2_excluded (va vb vc vd ve vf vg : Bool) :
    ((((!(va && vb)) && (!(vc && vd))) && ((!ve) || ((va == vc) && (vb == vd))) &&
      ((!((va && vc) || (vb && vd))) || ve) && (vf || vg) && ((va || vb) && (vc ||
      vd)) && (va == vc)) && (ve && (va && vd))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb vc vd : Bool,
    (((va && vc) || (vb && vd))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vc vd ve vf vg : Bool,
    (((ve && (vf && vg)) && ((!(va || vb)) && (!(vc || vd))))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem p2_possible : ∃ va vd ve : Bool,
    ((!(ve && (va && vd)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vb vc vd ve vf vg : Bool) :
    (((va && vc) || (vb && vd)) && ((ve && (vf && vg)) && ((!(va || vb)) && (!(vc ||
      vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

theorem g_p2_possible : ∃ va vb vc vd ve : Bool,
    (((va && vc) || (vb && vd)) && (!(ve && (va && vd)))) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vc vd ve vf vg : Bool,
    ((!(ve && (va && vd))) && ((ve && (vf && vg)) && ((!(va || vb)) && (!(vc ||
      vd))))) = true := by
  exact ⟨false, false, false, false, true, true, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vb vc vd ve vf vg : Bool) :
    (((va && vc) || (vb && vd)) && (!(ve && (va && vd))) && ((ve && (vf && vg)) &&
      ((!(va || vb)) && (!(vc || vd))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg; decide +kernel)

end Philosophy.Tests.Boolean.ShipOfTheseus
