module

import Init

/-!
# Grice · Conversational implicature

Can a competent editor say “some” after “exactly one” is mentioned?

A cooperative weak report about two files, with at least one read. One row describes the actual
completion, speaker access and rival answers. No probabilities or complete grammar.

## Boolean variables

* `vb` — both read
* `vk` — settles completion
* `va` — both is eligible
* `vp` — exactly one is eligible
* `vm` — exactly one mentioned earlier
* `vf` — focus matches the earlier contrast
* `vq` — both is relevant
* `vs` — both is structurally available

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* quantity — `¬((k ∧ b) ∧ a)`
* rival — `¬((k ∧ ¬b) ∧ p)`
* simple — `s`
* question — `q`
* menu — `(s ∧ q) → a`

Initial goal G — `¬b`

* P1 (allow) — `(¬k ∧ b) ∧ (a ∧ p)`
* P2 (forbid) — `k ∧ (a ∧ p)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Implicature

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vb vk va vp vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va)) = true := by
  exact ⟨false, false, true, false, true, true, by decide⟩

theorem r0_conclusion_witness : ∃ vb vk va vp vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va)) && (!(!vb))) = true := by
  exact ⟨true, false, true, false, true, true, by decide⟩

theorem r0_probe1_witness : ∃ vb vk va vp vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va)) && (((!vk) && vb) && (va && vp))) = true := by
  exact ⟨true, false, true, true, true, true, by decide⟩

theorem r0_probe2_excluded (vb vk va vp vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va)) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vq vs; decide +kernel)

-- Round 1. Set the access premise to k.

theorem r1_premises_witness : ∃ vb vk va vp vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vk) = true := by
  exact ⟨false, true, true, false, true, true, by decide⟩

theorem r1_conclusion_excluded (vb vk va vp vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vk) && (!(!vb))) = false := by
  first
  | grind
  | (revert vb vk va vp vq vs; decide +kernel)

theorem r1_probe1_excluded (vb vk va vp vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vk) && (((!vk) && vb) && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vq vs; decide +kernel)

theorem r1_probe2_excluded (vb vk va vp vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vk) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vq vs; decide +kernel)

-- Round 2. Set the mention premise to m.

theorem r2_premises_witness : ∃ vb vk va vp vm vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vk && vm) = true := by
  exact ⟨false, true, true, false, true, true, true, by decide⟩

theorem r2_conclusion_excluded (vb vk va vp vm vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vk && vm) && (!(!vb))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vq vs; decide +kernel)

theorem r2_probe1_excluded (vb vk va vp vm vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vk && vm) && (((!vk) && vb) && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vq vs; decide +kernel)

theorem r2_probe2_excluded (vb vk va vp vm vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vk && vm) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vq vs; decide +kernel)

-- Round 3. Remove the access premise.

theorem r3_premises_witness : ∃ vb vk va vp vm vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm) = true := by
  exact ⟨false, false, true, false, true, true, true, by decide⟩

theorem r3_conclusion_witness : ∃ vb vk va vp vm vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm) && (!(!vb))) = true := by
  exact ⟨true, false, true, false, true, true, true, by decide⟩

theorem r3_probe1_witness : ∃ vb vk va vp vm vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm) && (((!vk) && vb) && (va && vp))) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r3_probe2_excluded (vb vk va vp vm vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vq vs; decide +kernel)

-- Round 4. Set the reuse premise to m → p.

theorem r4_premises_witness : ∃ vb vk va vp vm vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!vm) || vp)) = true := by
  exact ⟨false, false, true, true, true, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ vb vk va vp vm vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!vm) || vp)) && (!(!vb))) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r4_probe1_witness : ∃ vb vk va vp vm vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!vm) || vp)) && (((!vk) && vb) && (va && vp))) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r4_probe2_excluded (vb vk va vp vm vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!vm) || vp)) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vq vs; decide +kernel)

-- Round 5. Test the goal ¬k.

theorem r5_premises_witness : ∃ vb vk va vp vm vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!vm) || vp)) = true := by
  exact ⟨false, false, true, true, true, true, true, by decide⟩

theorem r5_conclusion_excluded (vb vk va vp vm vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!vm) || vp)) && (!(!vk))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vq vs; decide +kernel)

theorem r5_original_witness : ∃ vb vk va vp vm vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!vm) || vp)) && (!(!vb))) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r5_probe1_witness : ∃ vb vk va vp vm vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!vm) || vp)) && (((!vk) && vb) && (va && vp))) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r5_probe2_excluded (vb vk va vp vm vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!vm) || vp)) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vq vs; decide +kernel)

-- Round 6. Set the reuse premise to (m ∧ f) → p.

theorem r6_premises_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!(vm && vf)) || vp)) = true := by
  exact ⟨false, false, true, false, true, false, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!(vm && vf)) || vp)) && (!(!vk))) = true := by
  exact ⟨false, true, true, false, true, false, true, true, by decide⟩

theorem r6_original_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!(vm && vf)) || vp)) && (!(!vb))) = true := by
  exact ⟨true, false, true, false, true, false, true, true, by decide⟩

theorem r6_probe1_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!(vm && vf)) || vp)) && (((!vk) && vb) && (va && vp))) = true := by
  exact ⟨true, false, true, true, true, false, true, true, by decide⟩

theorem r6_probe2_excluded (vb vk va vp vm vf vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!(vm && vf)) || vp)) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vf vq vs; decide +kernel)

-- Round 7. Set the focus premise to f.

theorem r7_premises_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!(vm && vf)) || vp) && vf) = true := by
  exact ⟨false, false, true, true, true, true, true, true, by decide⟩

theorem r7_conclusion_excluded (vb vk va vp vm vf vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!(vm && vf)) || vp) && vf) && (!(!vk))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vf vq vs; decide +kernel)

theorem r7_original_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!(vm && vf)) || vp) && vf) && (!(!vb))) = true := by
  exact ⟨true, false, true, true, true, true, true, true, by decide⟩

theorem r7_probe1_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!(vm && vf)) || vp) && vf) && (((!vk) && vb) && (va && vp))) = true := by
  exact ⟨true, false, true, true, true, true, true, true, by decide⟩

theorem r7_probe2_excluded (vb vk va vp vm vf vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vs && vq && ((!(vs && vq))
      || va) && vm && ((!(vm && vf)) || vp) && vf) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vf vq vs; decide +kernel)

-- Round 8. Remove the simple premise.

theorem r8_premises_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf) = true := by
  exact ⟨false, false, false, true, true, true, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf) && (!(!vk))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem r8_original_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf) && (!(!vb))) = true := by
  exact ⟨true, false, false, true, true, true, true, false, by decide⟩

theorem r8_probe1_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf) && (((!vk) && vb) && (va && vp))) = true := by
  exact ⟨true, false, true, true, true, true, true, false, by decide⟩

theorem r8_probe2_excluded (vb vk va vp vm vf vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vf vq vs; decide +kernel)

-- Round 9. Test the goal k → b.

theorem r9_premises_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf) = true := by
  exact ⟨false, false, false, true, true, true, true, false, by decide⟩

theorem r9_conclusion_excluded (vb vk va vp vm vf vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf) && (!((!vk) || vb))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vf vq vs; decide +kernel)

theorem r9_original_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf) && (!(!vb))) = true := by
  exact ⟨true, false, false, true, true, true, true, false, by decide⟩

theorem r9_probe1_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf) && (((!vk) && vb) && (va && vp))) = true := by
  exact ⟨true, false, true, true, true, true, true, false, by decide⟩

theorem r9_probe2_excluded (vb vk va vp vm vf vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vf vq vs; decide +kernel)

-- Round 10. Set the access premise to k.

theorem r10_premises_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    ((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf && vk) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem r10_conclusion_excluded (vb vk va vp vm vf vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf && vk) && (!((!vk) || vb))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vf vq vs; decide +kernel)

theorem r10_original_witness : ∃ vb vk va vp vm vf vq vs : Bool,
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf && vk) && (!(!vb))) = true := by
  exact ⟨true, true, false, true, true, true, true, false, by decide⟩

theorem r10_probe1_excluded (vb vk va vp vm vf vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf && vk) && (((!vk) && vb) && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vf vq vs; decide +kernel)

theorem r10_probe2_excluded (vb vk va vp vm vf vq vs : Bool) :
    (((!((vk && vb) && va)) && (!((vk && (!vb)) && vp)) && vq && ((!(vs && vq)) || va)
      && vm && ((!(vm && vf)) || vp) && vf && vk) && (vk && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp vm vf vq vs; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vb : Bool,
    ((!vb)) = true := by
  exact ⟨false, by decide⟩

theorem p1_for_p1_possible : ∃ vb vk va vp : Bool,
    ((((!vk) && vb) && (va && vp))) = true := by
  exact ⟨true, false, true, true, by decide⟩

theorem p2_possible : ∃ vk va vp : Bool,
    ((!(vk && (va && vp)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vb vk va vp : Bool) :
    ((!vb) && (((!vk) && vb) && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp; decide +kernel)

theorem g_p2_possible : ∃ vb vk va vp : Bool,
    ((!vb) && (!(vk && (va && vp)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vb vk va vp : Bool,
    ((!(vk && (va && vp))) && (((!vk) && vb) && (va && vp))) = true := by
  exact ⟨true, false, true, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vb vk va vp : Bool) :
    ((!vb) && (!(vk && (va && vp))) && (((!vk) && vb) && (va && vp))) = false := by
  first
  | grind
  | (revert vb vk va vp; decide +kernel)

end Philosophy.Tests.Boolean.Implicature
