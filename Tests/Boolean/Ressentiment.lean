module

import Init

/-!
# Nietzsche · Ressentiment and the slave revolt in morality

Does restraint after the threat ends reveal self-condemnation?

One recipient initially inclined to strike an outsider. Compare public restraint under possible
threat with restraint after its removal. A captive remains unable to strike. An independent
deterrent is inert until step 4. The complete rival account applies it to both occasions at step
5.

## Boolean variables

* `va` — recipient is able to strike
* `vc` — external threat deters striking if able
* `vv` — recipient accepts the critic as a moral authority
* `vm` — recipient takes the condemned portrait to describe their own impulse
* `vi` — recipient adopts the condemnation of that impulse
* `vd` — an independent reason deters striking
* `vr` — recipient refrains in public
* `vs` — recipient refrains after the threat is removed

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* route — `i ↔ (v ∧ m)`
* public — `r ↔ (¬a ∨ (c ∨ i))`
* private — `s ↔ (¬a ∨ i)`
* observed — `r`

Initial goal G — `i`

* P1 (allow) — `(a ∧ c) ∧ (r ∧ ¬i)`
* P2 (forbid) — `i ∧ ¬s`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Ressentiment

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vc vv vm vi vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vc vv vm vi vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr) && (!vi)) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r0_probe1_witness : ∃ va vc vv vm vi vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr) && ((va && vc) && (vr && (!vi)))) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r0_probe2_excluded (va vc vv vm vi vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vr vs; decide +kernel)

-- Round 1. Set the capacity premise to a.

theorem r1_premises_witness : ∃ va vc vv vm vi vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vc vv vm vi vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va) && (!vi)) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r1_probe1_witness : ∃ va vc vv vm vi vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va) && ((va && vc) && (vr && (!vi)))) = true := by
  exact ⟨true, true, false, false, false, true, false, by decide⟩

theorem r1_probe2_excluded (va vc vv vm vi vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vr vs; decide +kernel)

-- Round 2. Set the deference premise to v.

theorem r2_premises_witness : ∃ va vc vv vm vi vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va && vv) = true := by
  exact ⟨true, true, true, false, false, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vc vv vm vi vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va && vv) && (!vi)) = true := by
  exact ⟨true, true, true, false, false, true, false, by decide⟩

theorem r2_probe1_witness : ∃ va vc vv vm vi vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va && vv) && ((va && vc) && (vr && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, true, false, by decide⟩

theorem r2_probe2_excluded (va vc vv vm vi vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va && vv) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vr vs; decide +kernel)

-- Round 3. Set the persistence premise to s.

theorem r3_premises_witness : ∃ va vc vv vm vi vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va && vv && vs) = true := by
  exact ⟨true, false, true, true, true, true, true, by decide⟩

theorem r3_conclusion_excluded (va vc vv vm vi vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va && vv && vs) && (!vi)) = false := by
  first
  | grind
  | (revert va vc vv vm vi vr vs; decide +kernel)

theorem r3_probe1_excluded (va vc vv vm vi vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va && vv && vs) && ((va && vc) && (vr && (!vi)))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vr vs; decide +kernel)

theorem r3_probe2_excluded (va vc vv vm vi vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || vi)) &&
      vr && va && vv && vs) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vr vs; decide +kernel)

-- Round 4. Set the private premise to s ↔ (¬a ∨ (i ∨ d)).

theorem r4_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || (vi ||
      vd))) && vr && va && vv && vs) = true := by
  exact ⟨true, false, true, true, true, false, true, true, by decide⟩

theorem r4_conclusion_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || (vi ||
      vd))) && vr && va && vv && vs) && (!vi)) = true := by
  exact ⟨true, true, true, false, false, true, true, true, by decide⟩

theorem r4_probe1_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || (vi ||
      vd))) && vr && va && vv && vs) && ((va && vc) && (vr && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, true, true, true, by decide⟩

theorem r4_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || vi))) && (vs == ((!va) || (vi ||
      vd))) && vr && va && vv && vs) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 5. Set the public premise to r ↔ (¬a ∨ (c ∨ (i ∨ d))).

theorem r5_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs) = true := by
  exact ⟨true, false, true, true, true, false, true, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs) && (!vi)) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r5_probe1_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs) && ((va && vc) && (vr && (!vi)))) = true := by
  exact ⟨true, true, true, false, false, true, true, true, by decide⟩

theorem r5_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 6. Set the coercion premise to ¬c.

theorem r6_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs && (!vc)) = true := by
  exact ⟨true, false, true, true, true, false, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs && (!vc)) && (!vi)) = true := by
  exact ⟨true, false, true, false, false, true, true, true, by decide⟩

theorem r6_probe1_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs && (!vc)) && ((va && vc) && (vr && (!vi)))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r6_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs && (!vc)) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 7. Set the control premise to ¬d.

theorem r7_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs && (!vc) && (!vd)) = true := by
  exact ⟨true, false, true, true, true, false, true, true, by decide⟩

theorem r7_conclusion_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs && (!vc) && (!vd)) && (!vi)) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r7_probe1_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs && (!vc) && (!vd)) && ((va && vc) && (vr &&
      (!vi)))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r7_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && va && vv && vs && (!vc) && (!vd)) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 8. Remove the capacity premise.

theorem r8_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vv && vs && (!vc) && (!vd)) = true := by
  exact ⟨false, false, true, false, false, false, true, true, by decide⟩

theorem r8_conclusion_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vv && vs && (!vc) && (!vd)) && (!vi)) = true := by
  exact ⟨false, false, true, false, false, false, true, true, by decide⟩

theorem r8_probe1_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vv && vs && (!vc) && (!vd)) && ((va && vc) && (vr &&
      (!vi)))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r8_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vv && vs && (!vc) && (!vd)) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 9. Test the goal (a ∧ s) → m.

theorem r9_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vv && vs && (!vc) && (!vd)) = true := by
  exact ⟨false, false, true, false, false, false, true, true, by decide⟩

theorem r9_conclusion_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vv && vs && (!vc) && (!vd)) && (!((!(va && vs)) || vm))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r9_original_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vv && vs && (!vc) && (!vd)) && (!vi)) = true := by
  exact ⟨false, false, true, false, false, false, true, true, by decide⟩

theorem r9_probe1_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vv && vs && (!vc) && (!vd)) && ((va && vc) && (vr &&
      (!vi)))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r9_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vv && vs && (!vc) && (!vd)) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 10. Remove the deference premise.

theorem r10_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vs && (!vc) && (!vd)) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r10_conclusion_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vs && (!vc) && (!vd)) && (!((!(va && vs)) || vm))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r10_original_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vs && (!vc) && (!vd)) && (!vi)) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r10_probe1_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vs && (!vc) && (!vd)) && ((va && vc) && (vr && (!vi)))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r10_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    (((vi == (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va) ||
      (vi || vd))) && vr && vs && (!vc) && (!vd)) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 11. Set the route premise to i → (v ∧ m).

theorem r11_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && vs && (!vc) && (!vd)) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r11_conclusion_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && vs && (!vc) && (!vd)) && (!((!(va && vs)) || vm))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r11_original_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && vs && (!vc) && (!vd)) && (!vi)) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r11_probe1_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && vs && (!vc) && (!vd)) && ((va && vc) && (vr && (!vi)))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r11_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && vs && (!vc) && (!vd)) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 12. Remove the coercion premise.

theorem r12_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && vs && (!vd)) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r12_conclusion_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && vs && (!vd)) && (!((!(va && vs)) || vm))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r12_original_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && vs && (!vd)) && (!vi)) = true := by
  exact ⟨false, false, false, false, false, false, true, true, by decide⟩

theorem r12_probe1_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && vs && (!vd)) && ((va && vc) && (vr && (!vi)))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r12_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && vs && (!vd)) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 13. Remove the persistence premise.

theorem r13_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r13_conclusion_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && (!((!(va && vs)) || vm))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r13_original_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && (!vi)) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r13_probe1_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && ((va && vc) && (vr && (!vi)))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r13_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 14. Test the goal (a ∧ r) → i.

theorem r14_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r14_conclusion_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && (!((!(va && vr)) || vi))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r14_original_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && (!vi)) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r14_probe1_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && ((va && vc) && (vr && (!vi)))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r14_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Round 15. Test the goal (r ∧ ¬s) → (c ∧ ¬i).

theorem r15_premises_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    (((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r15_conclusion_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && (!((!(vr && (!vs))) || (vc && (!vi))))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

theorem r15_original_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && (!vi)) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r15_probe1_witness : ∃ va vc vv vm vi vd vr vs : Bool,
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && ((va && vc) && (vr && (!vi)))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, by decide⟩

theorem r15_probe2_excluded (va vc vv vm vi vd vr vs : Bool) :
    ((((!vi) || (vv && vm)) && (vr == ((!va) || (vc || (vi || vd)))) && (vs == ((!va)
      || (vi || vd))) && vr && (!vd)) && (vi && (!vs))) = false := by
  first
  | grind
  | (revert va vc vv vm vi vd vr vs; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vi : Bool,
    (vi) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ va vc vi vr : Bool,
    (((va && vc) && (vr && (!vi)))) = true := by
  exact ⟨true, true, false, true, by decide⟩

theorem p2_possible : ∃ vi vs : Bool,
    ((!(vi && (!vs)))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vc vi vr : Bool) :
    (vi && ((va && vc) && (vr && (!vi)))) = false := by
  first
  | grind
  | (revert va vc vi vr; decide +kernel)

theorem g_p2_possible : ∃ vi vs : Bool,
    (vi && (!(vi && (!vs)))) = true := by
  exact ⟨true, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vc vi vr vs : Bool,
    ((!(vi && (!vs))) && ((va && vc) && (vr && (!vi)))) = true := by
  exact ⟨true, true, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vc vi vr vs : Bool) :
    (vi && (!(vi && (!vs))) && ((va && vc) && (vr && (!vi)))) = false := by
  first
  | grind
  | (revert va vc vi vr vs; decide +kernel)

end Philosophy.Tests.Boolean.Ressentiment
