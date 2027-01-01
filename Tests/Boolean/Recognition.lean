module

import Init

/-!
# Hegel · Lordship and bondage

Does refusal after release expose earlier dissent?

One living worker answers one lord under force and then freely. Refusal can reflect strategic
silence. Neither the lord's aim nor reciprocal standing is observed.

## Boolean variables

* `vf` — initial coercion
* `va` — initial endorsement
* `vo` — initial obedience
* `vb` — later endorsement
* `vr` — later affirmative answer
* `vs` — later strategic withholding
* `vh` — protected hearing
* `vw` — employer can monitor the hearing

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* pressure — `f`
* command — `(o ↔ (f ∨ a))`
* refusal — `¬r`
* speech — `(r ↔ b)`
* transfer — `(a ↔ b)`

Initial goal G — `¬a`

* P1 (allow) — `(f ∧ (o ∧ (¬a ∧ ¬b)))`
* P2 (allow) — `(a ∧ (¬b ∧ (h ∧ ¬w)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Recognition

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vf va vo vb vr : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == vb) && (va == vb)) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem r0_conclusion_excluded (vf va vo vb vr : Bool) :
    ((vf && (vo == (vf || va)) && (!vr) && (vr == vb) && (va == vb)) && (!(!va))) = false := by
  first
  | grind
  | (revert vf va vo vb vr; decide +kernel)

theorem r0_probe1_witness : ∃ vf va vo vb vr : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == vb) && (va == vb)) && (vf && (vo &&
      ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem r0_probe2_excluded (vf va vo vb vr vh vw : Bool) :
    ((vf && (vo == (vf || va)) && (!vr) && (vr == vb) && (va == vb)) && (va && ((!vb)
      && (vh && (!vw))))) = false := by
  first
  | grind
  | (revert vf va vo vb vr vh vw; decide +kernel)

-- Round 1. Remove the transfer premise.

theorem r1_premises_witness : ∃ vf va vo vb vr : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == vb)) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vf va vo vb vr : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == vb)) && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vf va vo vb vr : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == vb)) && (vf && (vo && ((!va) &&
      (!vb))))) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem r1_probe2_witness : ∃ vf va vo vb vr vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == vb)) && (va && ((!vb) && (vh &&
      (!vw))))) = true := by
  exact ⟨true, true, true, false, false, true, false, by decide⟩

-- Round 2. Test the goal ¬b.

theorem r2_premises_witness : ∃ vf va vo vb vr : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == vb)) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem r2_conclusion_excluded (vf va vo vb vr : Bool) :
    ((vf && (vo == (vf || va)) && (!vr) && (vr == vb)) && (!(!vb))) = false := by
  first
  | grind
  | (revert vf va vo vb vr; decide +kernel)

theorem r2_original_witness : ∃ vf va vo vb vr : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == vb)) && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vf va vo vb vr : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == vb)) && (vf && (vo && ((!va) &&
      (!vb))))) = true := by
  exact ⟨true, false, true, false, false, by decide⟩

theorem r2_probe2_witness : ∃ vf va vo vb vr vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == vb)) && (va && ((!vb) && (vh &&
      (!vw))))) = true := by
  exact ⟨true, true, true, false, false, true, false, by decide⟩

-- Round 3. Set the speech premise to (r ↔ (b ∧ ¬s)).

theorem r3_premises_witness : ∃ vf va vo vb vr vs : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs)))) = true := by
  exact ⟨true, false, true, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vf va vo vb vr vs : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs)))) && (!(!vb))) = true := by
  exact ⟨true, false, true, true, false, true, by decide⟩

theorem r3_original_witness : ∃ vf va vo vb vr vs : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs)))) && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ vf va vo vb vr vs : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs)))) && (vf && (vo &&
      ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, by decide⟩

theorem r3_probe2_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs)))) && (va && ((!vb) &&
      (vh && (!vw))))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

-- Round 4. Set the privacy premise to (h → ¬s).

theorem r4_premises_witness : ∃ vf va vo vb vr vs vh : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)))
      && (!(!vb))) = true := by
  exact ⟨true, false, true, true, false, true, false, by decide⟩

theorem r4_original_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)))
      && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r4_probe1_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)))
      && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r4_probe2_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)))
      && (va && ((!vb) && (vh && (!vw))))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

-- Round 5. Set the interview premise to h.

theorem r5_premises_witness : ∃ vf va vo vb vr vs vh : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)) &&
      vh) = true := by
  exact ⟨true, false, true, false, false, false, true, by decide⟩

theorem r5_conclusion_excluded (vf va vo vb vr vs vh : Bool) :
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && vh) && (!(!vb))) = false := by
  first
  | grind
  | (revert vf va vo vb vr vs vh; decide +kernel)

theorem r5_original_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && vh) && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, false, true, by decide⟩

theorem r5_probe1_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && vh) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, true, by decide⟩

theorem r5_probe2_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && vh) && (va && ((!vb) && (vh && (!vw))))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

-- Round 6. Test the goal ¬a.

theorem r6_premises_witness : ∃ vf va vo vb vr vs vh : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)) &&
      vh) = true := by
  exact ⟨true, false, true, false, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && vh) && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, false, true, by decide⟩

theorem r6_probe1_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && vh) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, true, by decide⟩

theorem r6_probe2_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && vh) && (va && ((!vb) && (vh && (!vw))))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

-- Round 7. Set the transfer premise to (a → b).

theorem r7_premises_witness : ∃ vf va vo vb vr vs vh : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)) &&
      vh && ((!va) || vb)) = true := by
  exact ⟨true, false, true, false, false, false, true, by decide⟩

theorem r7_conclusion_excluded (vf va vo vb vr vs vh : Bool) :
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && vh && ((!va) || vb)) && (!(!va))) = false := by
  first
  | grind
  | (revert vf va vo vb vr vs vh; decide +kernel)

theorem r7_probe1_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && vh && ((!va) || vb)) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, true, by decide⟩

theorem r7_probe2_excluded (vf va vo vb vr vs vh vw : Bool) :
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && vh && ((!va) || vb)) && (va && ((!vb) && (vh && (!vw))))) = false := by
  first
  | grind
  | (revert vf va vo vb vr vs vh vw; decide +kernel)

-- Round 8. Remove the interview premise.

theorem r8_premises_witness : ∃ vf va vo vb vr vs vh : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)) &&
      ((!va) || vb)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!va) || vb)) && (!(!va))) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r8_probe1_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!va) || vb)) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r8_probe2_excluded (vf va vo vb vr vs vh vw : Bool) :
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!va) || vb)) && (va && ((!vb) && (vh && (!vw))))) = false := by
  first
  | grind
  | (revert vf va vo vb vr vs vh vw; decide +kernel)

-- Round 9. Set the transfer premise to (b → a).

theorem r9_premises_witness : ∃ vf va vo vb vr vs vh : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)) &&
      ((!vb) || va)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va)) && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va)) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r9_probe2_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va)) && (va && ((!vb) && (vh && (!vw))))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

-- Round 10. Test the goal (o ∧ ¬b).

theorem r10_premises_witness : ∃ vf va vo vb vr vs vh : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)) &&
      ((!vb) || va)) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va)) && (!(vo && (!vb)))) = true := by
  exact ⟨true, true, true, true, false, true, false, by decide⟩

theorem r10_original_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va)) && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va)) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, false, by decide⟩

theorem r10_probe2_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va)) && (va && ((!vb) && (vh && (!vw))))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

-- Round 11. Set the interview premise to h.

theorem r11_premises_witness : ∃ vf va vo vb vr vs vh : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs)) &&
      ((!vb) || va) && vh) = true := by
  exact ⟨true, false, true, false, false, false, true, by decide⟩

theorem r11_conclusion_excluded (vf va vo vb vr vs vh : Bool) :
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va) && vh) && (!(vo && (!vb)))) = false := by
  first
  | grind
  | (revert vf va vo vb vr vs vh; decide +kernel)

theorem r11_original_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va) && vh) && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, false, true, by decide⟩

theorem r11_probe1_witness : ∃ vf va vo vb vr vs vh : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va) && vh) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, true, by decide⟩

theorem r11_probe2_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!vh) || (!vs))
      && ((!vb) || va) && vh) && (va && ((!vb) && (vh && (!vw))))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

-- Round 12. Set the privacy premise to ((h ∧ ¬w) → ¬s).

theorem r12_premises_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!(vh && (!vw)))
      || (!vs)) && ((!vb) || va) && vh) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r12_conclusion_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!(vh && (!vw)))
      || (!vs)) && ((!vb) || va) && vh) && (!(vo && (!vb)))) = true := by
  exact ⟨true, true, true, true, false, true, true, true, by decide⟩

theorem r12_original_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!(vh && (!vw)))
      || (!vs)) && ((!vb) || va) && vh) && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r12_probe1_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!(vh && (!vw)))
      || (!vs)) && ((!vb) || va) && vh) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r12_probe2_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!(vh && (!vw)))
      || (!vs)) && ((!vb) || va) && vh) && (va && ((!vb) && (vh && (!vw))))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

-- Round 13. Set the audit premise to ¬w.

theorem r13_premises_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    (vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!(vh && (!vw)))
      || (!vs)) && ((!vb) || va) && vh && (!vw)) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r13_conclusion_excluded (vf va vo vb vr vs vh vw : Bool) :
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!(vh && (!vw)))
      || (!vs)) && ((!vb) || va) && vh && (!vw)) && (!(vo && (!vb)))) = false := by
  first
  | grind
  | (revert vf va vo vb vr vs vh vw; decide +kernel)

theorem r13_original_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!(vh && (!vw)))
      || (!vs)) && ((!vb) || va) && vh && (!vw)) && (!(!va))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

theorem r13_probe1_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!(vh && (!vw)))
      || (!vs)) && ((!vb) || va) && vh && (!vw)) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, false, false, true, false, by decide⟩

theorem r13_probe2_witness : ∃ vf va vo vb vr vs vh vw : Bool,
    ((vf && (vo == (vf || va)) && (!vr) && (vr == (vb && (!vs))) && ((!(vh && (!vw)))
      || (!vs)) && ((!vb) || va) && vh && (!vw)) && (va && ((!vb) && (vh && (!vw))))) = true := by
  exact ⟨true, true, true, false, false, false, true, false, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va : Bool,
    ((!va)) = true := by
  exact ⟨false, by decide⟩

theorem p1_for_p1_possible : ∃ vf va vo vb : Bool,
    ((vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem p2_for_p2_possible : ∃ va vb vh vw : Bool,
    ((va && ((!vb) && (vh && (!vw))))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vf va vo vb : Bool,
    ((!va) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem g_p2_for_p2_impossible (va vb vh vw : Bool) :
    ((!va) && (va && ((!vb) && (vh && (!vw))))) = false := by
  first
  | grind
  | (revert va vb vh vw; decide +kernel)

theorem p1_p2_for_p1_possible : ∃ vf va vo vb : Bool,
    ((vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem p1_p2_for_p2_possible : ∃ va vb vh vw : Bool,
    ((va && ((!vb) && (vh && (!vw))))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vf va vo vb : Bool,
    ((!va) && (vf && (vo && ((!va) && (!vb))))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem g_p1_p2_for_p2_impossible (va vb vh vw : Bool) :
    ((!va) && (va && ((!vb) && (vh && (!vw))))) = false := by
  first
  | grind
  | (revert va vb vh vw; decide +kernel)

end Philosophy.Tests.Boolean.Recognition
