module

import Init

/-!
# Nāgārjuna · The mover moves

Does erasing a description remove the walk?

Each of two descriptions of going picks one event, one power and one owner. Occasions may
differ. Removing a token removes all descriptions of it.

## Boolean variables

* `va` — first description recorded
* `vb` — second description recorded
* `vd` — another description survives either single record deletion
* `vt` — distinct event tokens
* `ve` — a recorded going survives either token deletion
* `vp` — distinct powers
* `vo` — distinct owners
* `vk` — occasion and kind coincide

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* records — `a ∧ b`
* deletion — `d ↔ (a ∧ b)`
* tokens — `e ↔ (d ∧ t)`
* owner — `o → p`
* occurrence — `p → t`

Initial goal G — `d → o`

* P1 (allow) — `(d ∧ ¬t) ∧ ¬e`
* P2 (forbid) — `(e ∧ k) ∧ ¬o`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Mover

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vd vt ve vp vo : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt)) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vd vt ve vp vo : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt)) && (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vd vt ve vp vo : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt)) && ((vd && (!vt)) && (!ve))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r0_probe2_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt)) && ((ve && vk) && (!vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

-- Round 1. Set the context premise to k.

theorem r1_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && vk) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r1_probe1_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && ((vd && (!vt)) && (!ve))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r1_probe2_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && ((ve && vk) && (!vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

-- Round 2. Set the duplicate premise to ¬t.

theorem r2_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && vk && (!vt)) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && (!vt)) && (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r2_probe1_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && (!vt)) && ((vd && (!vt)) && (!ve))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r2_probe2_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && (!vt)) && ((ve && vk) && (!vo))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

-- Round 3. Test the goal d ∧ ¬e.

theorem r3_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && vk && (!vt)) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r3_conclusion_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && (!vt)) && (!(vd && (!ve)))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r3_original_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && (!vt)) && (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r3_probe1_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && (!vt)) && ((vd && (!vt)) && (!ve))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r3_probe2_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && (!vt)) && ((ve && vk) && (!vo))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

-- Round 4. Remove the duplicate premise.

theorem r4_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && vk) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && (!(vd && (!ve)))) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

theorem r4_original_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r4_probe1_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && ((vd && (!vt)) && (!ve))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r4_probe2_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && ((ve && vk) && (!vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

-- Round 5. Test the goal e → o.

theorem r5_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && vk) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && (!((!ve) || vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

theorem r5_original_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r5_probe1_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && ((vd && (!vt)) && (!ve))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem r5_probe2_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk) && ((ve && vk) && (!vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

-- Round 6. Set the evidence premise to e.

theorem r6_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && vk && ve) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve) && (!((!ve) || vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

theorem r6_original_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve) && (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

theorem r6_probe1_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve) && ((vd && (!vt)) && (!ve))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r6_probe2_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve) && ((ve && vk) && (!vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, true, by decide⟩

-- Round 7. Set the powers premise to (k ∧ t) → p.

theorem r7_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && vk && ve && ((!(vk && vt)) || vp)) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp)) && (!((!ve) || vo))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r7_original_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp)) && (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r7_probe1_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp)) && ((vd && (!vt)) && (!ve))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r7_probe2_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp)) && ((ve && vk) && (!vo))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

-- Round 8. Test the goal p ∧ ¬o.

theorem r8_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && vk && ve && ((!(vk && vt)) || vp)) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp)) && (!(vp && (!vo)))) = true := by
  exact ⟨true, true, true, true, true, true, true, true, by decide⟩

theorem r8_original_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp)) && (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r8_probe1_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp)) && ((vd && (!vt)) && (!ve))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r8_probe2_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp)) && ((ve && vk) && (!vo))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

-- Round 9. Set the ownership premise to (k ∧ p) → o.

theorem r9_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && vk && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) = true := by
  exact ⟨true, true, true, true, true, true, true, true, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      (!(vp && (!vo)))) = true := by
  exact ⟨true, true, true, true, true, true, true, true, by decide⟩

theorem r9_original_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      (!((!vd) || vo))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r9_probe1_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      ((vd && (!vt)) && (!ve))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r9_probe2_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      ((ve && vk) && (!vo))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

-- Round 10. Test the goal e → o.

theorem r10_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && vk && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) = true := by
  exact ⟨true, true, true, true, true, true, true, true, by decide⟩

theorem r10_conclusion_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      (!((!ve) || vo))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r10_original_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      (!((!vd) || vo))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r10_probe1_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      ((vd && (!vt)) && (!ve))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r10_probe2_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && vk && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      ((ve && vk) && (!vo))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

-- Round 11. Remove the context premise.

theorem r11_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) = true := by
  exact ⟨true, true, true, true, true, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      (!((!ve) || vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, by decide⟩

theorem r11_original_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, by decide⟩

theorem r11_probe1_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) && ((vd
      && (!vt)) && (!ve))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r11_probe2_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) && ((ve
      && vk) && (!vo))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

-- Round 12. Test the goal (e ∧ k) → o.

theorem r12_premises_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    ((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) && ((!vp)
      || vt) && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) = true := by
  exact ⟨true, true, true, true, true, false, false, false, by decide⟩

theorem r12_conclusion_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      (!((!(ve && vk)) || vo))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r12_original_witness : ∃ va vb vd vt ve vp vo vk : Bool,
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) &&
      (!((!vd) || vo))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, by decide⟩

theorem r12_probe1_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) && ((vd
      && (!vt)) && (!ve))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

theorem r12_probe2_excluded (va vb vd vt ve vp vo vk : Bool) :
    (((va && vb) && (vd == (va && vb)) && (ve == (vd && vt)) && ((!vo) || vp) &&
      ((!vp) || vt) && ve && ((!(vk && vt)) || vp) && ((!(vk && vp)) || vo)) && ((ve
      && vk) && (!vo))) = false := by
  first
  | grind
  | (revert va vb vd vt ve vp vo vk; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vd vo : Bool,
    (((!vd) || vo)) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vd vt ve : Bool,
    (((vd && (!vt)) && (!ve))) = true := by
  exact ⟨true, false, false, by decide⟩

theorem p2_possible : ∃ ve vo vk : Bool,
    ((!((ve && vk) && (!vo)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vd vt ve vo : Bool,
    (((!vd) || vo) && ((vd && (!vt)) && (!ve))) = true := by
  exact ⟨true, false, false, true, by decide⟩

theorem g_p2_possible : ∃ vd ve vo vk : Bool,
    (((!vd) || vo) && (!((ve && vk) && (!vo)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vd vt ve vo vk : Bool,
    ((!((ve && vk) && (!vo))) && ((vd && (!vt)) && (!ve))) = true := by
  exact ⟨true, false, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vd vt ve vo vk : Bool,
    (((!vd) || vo) && (!((ve && vk) && (!vo))) && ((vd && (!vt)) && (!ve))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

end Philosophy.Tests.Boolean.Mover
