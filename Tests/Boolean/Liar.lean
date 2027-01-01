module

import Init

/-!
# Priest · The Liar and dialetheism

Does splitting the temporary alias block the indirect Curry proof?

Test one route through an indirect Curry proof. One alias feeds the antecedent and two
successive unpackings feed its conditional. Packing stays available. When licensed, closed
detachment incurs no extra resource cost. No search over other proofs.

## Boolean variables

* `vl` — alias points to the conditional name
* `vu` — both unary unpackings legal
* `vg` — Liar has both signs
* `vd` — detachment licensed
* `vs` — detachment splits open resources
* `vt` — second temporary alias available
* `vk` — discharge may absorb two copies
* `vi` — inner detachment succeeds in this tree
* `vz` — this tree closes

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* graph — `(l ∧ g)`
* rules — `(u ∧ d)`
* context — `(¬s ∧ ¬t)`
* branch — `(i ↔ ((l ∧ u) ∧ (d ∧ (¬s ∨ t))))`
* closure — `(z ↔ (i ∧ ((¬s ∨ ¬t) ∨ k)))`

Initial goal G — `z`

* P1 (allow) — `(s ∧ (¬t ∧ (u ∧ (d ∧ (l ∧ ¬i)))))`
* P2 (forbid) — `(s ∧ (t ∧ (¬k ∧ z)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Liar

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    ((vl && vg) && (vu && vd) && ((!vs) && (!vt)) && (vi == ((vl && vu) && (vd &&
      ((!vs) || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) = true := by
  exact ⟨true, true, true, true, false, false, false, true, true, by decide⟩

theorem r0_conclusion_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && ((!vs) && (!vt)) && (vi == ((vl && vu) && (vd &&
      ((!vs) || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (!vz)) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r0_probe1_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && ((!vs) && (!vt)) && (vi == ((vl && vu) && (vd &&
      ((!vs) || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (vs && ((!vt)
      && (vu && (vd && (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r0_probe2_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && ((!vs) && (!vt)) && (vi == ((vl && vu) && (vd &&
      ((!vs) || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (vs && (vt &&
      ((!vk) && vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

-- Round 1. Set the context premise to (s ∧ ¬t).

theorem r1_premises_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    ((vl && vg) && (vu && vd) && (vs && (!vt)) && (vi == ((vl && vu) && (vd && ((!vs)
      || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (((vl && vg) && (vu && vd) && (vs && (!vt)) && (vi == ((vl && vu) && (vd && ((!vs)
      || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (!vz)) = true := by
  exact ⟨true, true, true, true, true, false, false, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (((vl && vg) && (vu && vd) && (vs && (!vt)) && (vi == ((vl && vu) && (vd && ((!vs)
      || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (vs && ((!vt) && (vu
      && (vd && (vl && (!vi))))))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, false, by decide⟩

theorem r1_probe2_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && (!vt)) && (vi == ((vl && vu) && (vd && ((!vs)
      || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (vs && (vt && ((!vk)
      && vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

-- Round 2. Test the goal ¬i.

theorem r2_premises_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    ((vl && vg) && (vu && vd) && (vs && (!vt)) && (vi == ((vl && vu) && (vd && ((!vs)
      || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, false, by decide⟩

theorem r2_conclusion_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && (!vt)) && (vi == ((vl && vu) && (vd && ((!vs)
      || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (!(!vi))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r2_original_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (((vl && vg) && (vu && vd) && (vs && (!vt)) && (vi == ((vl && vu) && (vd && ((!vs)
      || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (!vz)) = true := by
  exact ⟨true, true, true, true, true, false, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (((vl && vg) && (vu && vd) && (vs && (!vt)) && (vi == ((vl && vu) && (vd && ((!vs)
      || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (vs && ((!vt) && (vu
      && (vd && (vl && (!vi))))))) = true := by
  exact ⟨true, true, true, true, true, false, false, false, false, by decide⟩

theorem r2_probe2_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && (!vt)) && (vi == ((vl && vu) && (vd && ((!vs)
      || vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (vs && (vt && ((!vk)
      && vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

-- Round 3. Set the context premise to (s ∧ t).

theorem r3_premises_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    ((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (!(!vi))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r3_original_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (!vz)) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r3_probe1_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (vs && ((!vt) && (vu &&
      (vd && (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r3_probe2_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (vs && (vt && ((!vk) &&
      vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

-- Round 4. Test the goal z.

theorem r4_premises_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    ((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r4_conclusion_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (!vz)) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r4_probe1_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (vs && ((!vt) && (vu &&
      (vd && (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r4_probe2_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk)))) && (vs && (vt && ((!vk) &&
      vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

-- Round 5. Set the discharge premise to ¬k.

theorem r5_premises_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    ((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && (!vk)) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && (!vk)) && (!vz)) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r5_probe1_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && (!vk)) && (vs && ((!vt) &&
      (vu && (vd && (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r5_probe2_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && (!vk)) && (vs && (vt &&
      ((!vk) && vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

-- Round 6. Test the goal (i ∧ ¬z).

theorem r6_premises_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    ((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && (!vk)) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r6_conclusion_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && (!vk)) && (!(vi &&
      (!vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r6_original_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && (!vk)) && (!vz)) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r6_probe1_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && (!vk)) && (vs && ((!vt) &&
      (vu && (vd && (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r6_probe2_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && (!vk)) && (vs && (vt &&
      ((!vk) && vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

-- Round 7. Set the discharge premise to k.

theorem r7_premises_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    ((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) = true := by
  exact ⟨true, true, true, true, true, true, true, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (!(vi && (!vz)))) = true := by
  exact ⟨true, true, true, true, true, true, true, true, true, by decide⟩

theorem r7_original_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (!vz)) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r7_probe1_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && ((!vt) &&
      (vu && (vd && (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r7_probe2_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && (vt &&
      ((!vk) && vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

-- Round 8. Test the goal z.

theorem r8_premises_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    ((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) = true := by
  exact ⟨true, true, true, true, true, true, true, true, true, by decide⟩

theorem r8_conclusion_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (!vz)) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r8_probe1_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && ((!vt) &&
      (vu && (vd && (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r8_probe2_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    (((vl && vg) && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) ||
      vt)))) && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && (vt &&
      ((!vk) && vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

-- Round 9. Set the graph premise to g.

theorem r9_premises_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    (vg && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt))))
      && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) = true := by
  exact ⟨false, true, true, true, true, true, true, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ vl vu vg vd vs vt vk vi vz : Bool,
    ((vg && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt))))
      && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (!vz)) = true := by
  exact ⟨false, true, true, true, true, true, true, false, false, by decide⟩

theorem r9_probe1_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    ((vg && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt))))
      && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && ((!vt) && (vu &&
      (vd && (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

theorem r9_probe2_excluded (vl vu vg vd vs vt vk vi vz : Bool) :
    ((vg && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt))))
      && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && (vt && ((!vk) &&
      vz)))) = false := by
  first
  | grind
  | (revert vl vu vg vd vs vt vk vi vz; decide +kernel)

-- Round 10. Set the graph premise to l.

theorem r10_premises_witness : ∃ vl vu vd vs vt vk vi vz : Bool,
    (vl && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt))))
      && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) = true := by
  exact ⟨true, true, true, true, true, true, true, true, by decide⟩

theorem r10_conclusion_excluded (vl vu vd vs vt vk vi vz : Bool) :
    ((vl && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt))))
      && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (!vz)) = false := by
  first
  | grind
  | (revert vl vu vd vs vt vk vi vz; decide +kernel)

theorem r10_probe1_excluded (vl vu vd vs vt vk vi vz : Bool) :
    ((vl && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt))))
      && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && ((!vt) && (vu &&
      (vd && (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vd vs vt vk vi vz; decide +kernel)

theorem r10_probe2_excluded (vl vu vd vs vt vk vi vz : Bool) :
    ((vl && (vu && vd) && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt))))
      && (vz == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && (vt && ((!vk) &&
      vz)))) = false := by
  first
  | grind
  | (revert vl vu vd vs vt vk vi vz; decide +kernel)

-- Round 11. Set the rules premise to u.

theorem r11_premises_witness : ∃ vl vu vd vs vt vk vi vz : Bool,
    (vl && vu && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt)))) && (vz ==
      (vi && (((!vs) || (!vt)) || vk))) && vk) = true := by
  exact ⟨true, true, false, true, true, true, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vl vu vd vs vt vk vi vz : Bool,
    ((vl && vu && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt)))) && (vz
      == (vi && (((!vs) || (!vt)) || vk))) && vk) && (!vz)) = true := by
  exact ⟨true, true, false, true, true, true, false, false, by decide⟩

theorem r11_probe1_excluded (vl vu vd vs vt vk vi vz : Bool) :
    ((vl && vu && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt)))) && (vz
      == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && ((!vt) && (vu && (vd &&
      (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vd vs vt vk vi vz; decide +kernel)

theorem r11_probe2_excluded (vl vu vd vs vt vk vi vz : Bool) :
    ((vl && vu && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt)))) && (vz
      == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && (vt && ((!vk) && vz)))) = false := by
  first
  | grind
  | (revert vl vu vd vs vt vk vi vz; decide +kernel)

-- Round 12. Test the goal (z ↔ d).

theorem r12_premises_witness : ∃ vl vu vd vs vt vk vi vz : Bool,
    (vl && vu && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt)))) && (vz ==
      (vi && (((!vs) || (!vt)) || vk))) && vk) = true := by
  exact ⟨true, true, false, true, true, true, false, false, by decide⟩

theorem r12_conclusion_excluded (vl vu vd vs vt vk vi vz : Bool) :
    ((vl && vu && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt)))) && (vz
      == (vi && (((!vs) || (!vt)) || vk))) && vk) && (!(vz == vd))) = false := by
  first
  | grind
  | (revert vl vu vd vs vt vk vi vz; decide +kernel)

theorem r12_original_witness : ∃ vl vu vd vs vt vk vi vz : Bool,
    ((vl && vu && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt)))) && (vz
      == (vi && (((!vs) || (!vt)) || vk))) && vk) && (!vz)) = true := by
  exact ⟨true, true, false, true, true, true, false, false, by decide⟩

theorem r12_probe1_excluded (vl vu vd vs vt vk vi vz : Bool) :
    ((vl && vu && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt)))) && (vz
      == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && ((!vt) && (vu && (vd &&
      (vl && (!vi))))))) = false := by
  first
  | grind
  | (revert vl vu vd vs vt vk vi vz; decide +kernel)

theorem r12_probe2_excluded (vl vu vd vs vt vk vi vz : Bool) :
    ((vl && vu && (vs && vt) && (vi == ((vl && vu) && (vd && ((!vs) || vt)))) && (vz
      == (vi && (((!vs) || (!vt)) || vk))) && vk) && (vs && (vt && ((!vk) && vz)))) = false := by
  first
  | grind
  | (revert vl vu vd vs vt vk vi vz; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vz : Bool,
    (vz) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vl vu vd vs vt vi : Bool,
    ((vs && ((!vt) && (vu && (vd && (vl && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem p2_possible : ∃ vs vt vk vz : Bool,
    ((!(vs && (vt && ((!vk) && vz))))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vl vu vd vs vt vi vz : Bool,
    (vz && (vs && ((!vt) && (vu && (vd && (vl && (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, false, true, by decide⟩

theorem g_p2_possible : ∃ vs vt vk vz : Bool,
    (vz && (!(vs && (vt && ((!vk) && vz))))) = true := by
  exact ⟨false, false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vl vu vd vs vt vk vi vz : Bool,
    ((!(vs && (vt && ((!vk) && vz)))) && (vs && ((!vt) && (vu && (vd && (vl &&
      (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vl vu vd vs vt vk vi vz : Bool,
    (vz && (!(vs && (vt && ((!vk) && vz)))) && (vs && ((!vt) && (vu && (vd && (vl &&
      (!vi))))))) = true := by
  exact ⟨true, true, true, true, false, false, false, true, by decide⟩

end Philosophy.Tests.Boolean.Liar
