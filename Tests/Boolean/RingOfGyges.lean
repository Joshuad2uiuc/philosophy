module

import Init

/-!
# Plato · The Ring of Gyges

Can the invisible philosopher decline a turn at governing?

Serving earns no extra reward. Self-command after refusal is lower or equal. Secret refusal
either ties or frees time for study. Compare city-trained and self-taught philosophers with no
other source of duty in view.

## Boolean variables

* `ve` — the city educated this philosopher
* `vt` — the philosopher's turn has arrived
* `vd` — an unpaid educational debt obtains
* `vo` — serving now is obligatory
* `vh` — declining leaves less self-command than serving
* `vg` — declining leaves more time for study
* `vr` — refusal is among the best choices
* `vk` — the philosopher has served one full rotation already

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* formation — `e`
* assignment — `t`
* debt — `d ↔ e`
* turn — `o ↔ (d ∧ t)`
* margin — `¬h`
* reward — `¬g`
* ranking — `r ↔ ¬h`

Initial goal G — `o → ¬r`

* P1 (allow) — `(e ∧ t) ∧ (o ∧ ¬h)`
* P2 (forbid) — `¬e ∧ (t ∧ o)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.RingOfGyges

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ ve vt vd vo vh vg vr : Bool,
    (ve && vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (!vg) && (vr == (!vh))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r0_conclusion_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((ve && vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (!vg) && (vr == (!vh)))
      && (!((!vo) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r0_probe1_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((ve && vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (!vg) && (vr == (!vh)))
      && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem r0_probe2_excluded (ve vt vd vo vh vg vr : Bool) :
    ((ve && vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (!vg) && (vr == (!vh)))
      && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr; decide +kernel)

-- Round 1. Set the reward premise to g.

theorem r1_premises_witness : ∃ ve vt vd vo vh vg vr : Bool,
    (ve && vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r1_conclusion_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((ve && vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) &&
      (!((!vo) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r1_probe1_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((ve && vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) &&
      ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r1_probe2_excluded (ve vt vd vo vh vg vr : Bool) :
    ((ve && vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) &&
      ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr; decide +kernel)

-- Round 2. Remove the formation premise.

theorem r2_premises_witness : ∃ ve vt vd vo vh vg vr : Bool,
    (vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) = true := by
  exact ⟨false, true, false, false, false, true, true, by decide⟩

theorem r2_conclusion_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) &&
      (!((!vo) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r2_probe1_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) && ((ve
      && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r2_probe2_excluded (ve vt vd vo vh vg vr : Bool) :
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) &&
      ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr; decide +kernel)

-- Round 3. Test the goal r → ¬d.

theorem r3_premises_witness : ∃ ve vt vd vo vh vg vr : Bool,
    (vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) = true := by
  exact ⟨false, true, false, false, false, true, true, by decide⟩

theorem r3_conclusion_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) &&
      (!((!vr) || (!vd)))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r3_original_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) &&
      (!((!vo) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r3_probe1_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) && ((ve
      && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r3_probe2_excluded (ve vt vd vo vh vg vr : Bool) :
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && vg && (vr == (!vh))) &&
      ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr; decide +kernel)

-- Round 4. Remove the reward premise.

theorem r4_premises_witness : ∃ ve vt vd vo vh vr : Bool,
    (vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == (!vh))) = true := by
  exact ⟨false, true, false, false, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ ve vt vd vo vh vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == (!vh))) && (!((!vr) ||
      (!vd)))) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

theorem r4_original_witness : ∃ ve vt vd vo vh vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == (!vh))) && (!((!vo) ||
      (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

theorem r4_probe1_witness : ∃ ve vt vd vo vh vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == (!vh))) && ((ve && vt)
      && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, true, by decide⟩

theorem r4_probe2_excluded (ve vt vd vo vh vr : Bool) :
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == (!vh))) && ((!ve) &&
      (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vr; decide +kernel)

-- Round 5. Set the ranking premise to r ↔ (¬h ∧ (g ∨ ¬o)).

theorem r5_premises_witness : ∃ ve vt vd vo vh vg vr : Bool,
    (vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo))))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo))))) && (!((!vr) || (!vd)))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r5_original_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo))))) && (!((!vo) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r5_probe1_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo))))) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r5_probe2_excluded (ve vt vd vo vh vg vr : Bool) :
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo))))) && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr; decide +kernel)

-- Round 6. Test the goal (o ∧ ¬g) → ¬r.

theorem r6_premises_witness : ∃ ve vt vd vo vh vg vr : Bool,
    (vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo))))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r6_conclusion_excluded (ve vt vd vo vh vg vr : Bool) :
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo))))) && (!((!(vo && (!vg))) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr; decide +kernel)

theorem r6_original_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo))))) && (!((!vo) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, true, by decide⟩

theorem r6_probe1_witness : ∃ ve vt vd vo vh vg vr : Bool,
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo))))) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r6_probe2_excluded (ve vt vd vo vh vg vr : Bool) :
    ((vt && (vd == ve) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo))))) && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr; decide +kernel)

-- Round 7. Set the debt premise to d ↔ (e ∧ ¬k).

theorem r7_premises_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    (vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo))))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r7_conclusion_excluded (ve vt vd vo vh vg vr vk : Bool) :
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo))))) && (!((!(vo && (!vg))) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

theorem r7_original_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo))))) && (!((!vo) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, true, false, by decide⟩

theorem r7_probe1_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo))))) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r7_probe2_excluded (ve vt vd vo vh vg vr vk : Bool) :
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo))))) && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

-- Round 8. Test the goal (e ∧ t) → ¬r.

theorem r8_premises_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    (vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo))))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo))))) && (!((!(ve && vt)) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, true, false, by decide⟩

theorem r8_original_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo))))) && (!((!vo) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, true, false, by decide⟩

theorem r8_probe1_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo))))) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r8_probe2_excluded (ve vt vd vo vh vg vr vk : Bool) :
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo))))) && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

-- Round 9. Set the reward premise to ¬g.

theorem r9_premises_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    (vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo)))) && (!vg)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo)))) && (!vg)) && (!((!(ve && vt)) || (!vr)))) = true := by
  exact ⟨true, true, false, false, false, false, true, true, by decide⟩

theorem r9_original_excluded (ve vt vd vo vh vg vr vk : Bool) :
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo)))) && (!vg)) && (!((!vo) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

theorem r9_probe1_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo)))) && (!vg)) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r9_probe2_excluded (ve vt vd vo vh vg vr vk : Bool) :
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo)))) && (!vg)) && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

-- Round 10. Set the outstanding premise to ¬k.

theorem r10_premises_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    (vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo)))) && (!vg) && (!vk)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r10_conclusion_excluded (ve vt vd vo vh vg vr vk : Bool) :
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo)))) && (!vg) && (!vk)) && (!((!(ve && vt)) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

theorem r10_original_excluded (ve vt vd vo vh vg vr vk : Bool) :
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo)))) && (!vg) && (!vk)) && (!((!vo) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

theorem r10_probe1_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo)))) && (!vg) && (!vk)) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r10_probe2_excluded (ve vt vd vo vh vg vr vk : Bool) :
    ((vt && (vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) &&
      (vg || (!vo)))) && (!vg) && (!vk)) && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

-- Round 11. Remove the assignment premise.

theorem r11_premises_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    ((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo)))) && (!vg) && (!vk)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r11_conclusion_excluded (ve vt vd vo vh vg vr vk : Bool) :
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo)))) && (!vg) && (!vk)) && (!((!(ve && vt)) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

theorem r11_original_excluded (ve vt vd vo vh vg vr vk : Bool) :
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo)))) && (!vg) && (!vk)) && (!((!vo) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

theorem r11_probe1_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo)))) && (!vg) && (!vk)) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r11_probe2_excluded (ve vt vd vo vh vg vr vk : Bool) :
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo)))) && (!vg) && (!vk)) && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

-- Round 12. Remove the reward premise.

theorem r12_premises_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    ((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo)))) && (!vk)) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo)))) && (!vk)) && (!((!(ve && vt)) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, true, false, by decide⟩

theorem r12_original_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo)))) && (!vk)) && (!((!vo) || (!vr)))) = true := by
  exact ⟨true, true, true, true, false, true, true, false, by decide⟩

theorem r12_probe1_witness : ∃ ve vt vd vo vh vg vr vk : Bool,
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo)))) && (!vk)) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem r12_probe2_excluded (ve vt vd vo vh vg vr vk : Bool) :
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (vg ||
      (!vo)))) && (!vk)) && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vg vr vk; decide +kernel)

-- Round 13. Set the ranking premise to r ↔ (¬h ∧ ¬o).

theorem r13_premises_witness : ∃ ve vt vd vo vh vr vk : Bool,
    ((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (!vo)))
      && (!vk)) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r13_conclusion_excluded (ve vt vd vo vh vr vk : Bool) :
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (!vo)))
      && (!vk)) && (!((!(ve && vt)) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vr vk; decide +kernel)

theorem r13_original_excluded (ve vt vd vo vh vr vk : Bool) :
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (!vo)))
      && (!vk)) && (!((!vo) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vr vk; decide +kernel)

theorem r13_probe1_witness : ∃ ve vt vd vo vh vr vk : Bool,
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (!vo)))
      && (!vk)) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r13_probe2_excluded (ve vt vd vo vh vr vk : Bool) :
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (!vh) && (vr == ((!vh) && (!vo)))
      && (!vk)) && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vr vk; decide +kernel)

-- Round 14. Remove the margin premise.

theorem r14_premises_witness : ∃ ve vt vd vo vh vr vk : Bool,
    ((vd == (ve && (!vk))) && (vo == (vd && vt)) && (vr == ((!vh) && (!vo))) && (!vk)) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r14_conclusion_excluded (ve vt vd vo vh vr vk : Bool) :
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (vr == ((!vh) && (!vo))) &&
      (!vk)) && (!((!(ve && vt)) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vr vk; decide +kernel)

theorem r14_original_excluded (ve vt vd vo vh vr vk : Bool) :
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (vr == ((!vh) && (!vo))) &&
      (!vk)) && (!((!vo) || (!vr)))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vr vk; decide +kernel)

theorem r14_probe1_witness : ∃ ve vt vd vo vh vr vk : Bool,
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (vr == ((!vh) && (!vo))) &&
      (!vk)) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, true, false, false, false, by decide⟩

theorem r14_probe2_excluded (ve vt vd vo vh vr vk : Bool) :
    (((vd == (ve && (!vk))) && (vo == (vd && vt)) && (vr == ((!vh) && (!vo))) &&
      (!vk)) && ((!ve) && (vt && vo))) = false := by
  first
  | grind
  | (revert ve vt vd vo vh vr vk; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vo vr : Bool,
    (((!vo) || (!vr))) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ ve vt vo vh : Bool,
    (((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, false, by decide⟩

theorem p2_possible : ∃ ve vt vo : Bool,
    ((!((!ve) && (vt && vo)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ ve vt vo vh vr : Bool,
    (((!vo) || (!vr)) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

theorem g_p2_possible : ∃ ve vt vo vr : Bool,
    (((!vo) || (!vr)) && (!((!ve) && (vt && vo)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ ve vt vo vh : Bool,
    ((!((!ve) && (vt && vo))) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ ve vt vo vh vr : Bool,
    (((!vo) || (!vr)) && (!((!ve) && (vt && vo))) && ((ve && vt) && (vo && (!vh)))) = true := by
  exact ⟨true, true, true, false, false, by decide⟩

end Philosophy.Tests.Boolean.RingOfGyges
