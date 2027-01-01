module

import Init

/-!
# Kant · Existence and the ontological proof

Can the same positive profile have a different actual bearer at every stop?

Here sees remote worlds U and V and may see itself. All worlds see U. U sees only itself and
possibly V. Two bearers share a fixed profile and an outsider can always be present. Positivity
at every world means satisfaction by the first bearer at U, irrespective of presence. Only the
separate presence test is enumerated.

## Boolean variables

* `va` — first present at U
* `vb` — second present at U
* `vc` — first present at V
* `vd` — second present at V
* `ve` — first present here
* `vf` — second present here
* `vs` — here sees itself
* `vg` — profile has an actual match at every world accessible from here
* `vm` — one bearer present in both remote worlds
* `vx` — U also sees V

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* recurrence — `g ↔ (((a ∨ b) ∧ (c ∨ d)) ∧ (s → (e ∨ f)))`
* common — `m ↔ ((a ∧ c) ∨ (b ∧ d))`
* observed — `g`

Initial goal G — `e ∨ f`

* P1 (allow) — `g ∧ ¬m`
* P2 (forbid) — `(s ∧ g) ∧ ¬(e ∨ f)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Existence

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf vs vg vm : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg) = true := by
  exact ⟨false, true, true, false, false, false, false, true, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vc vd ve vf vs vg vm : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg) && (!(ve || vf))) = true := by
  exact ⟨false, true, true, false, false, false, false, true, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vc vd ve vf vs vg vm : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg) && (vg && (!vm))) = true := by
  exact ⟨false, true, true, false, false, false, false, true, false, by decide⟩

theorem r0_probe2_excluded (va vb vc vd ve vf vs vg vm : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg) && ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm; decide +kernel)

-- Round 1. Set the remote premise to a.

theorem r1_premises_witness : ∃ va vb vc vd ve vf vs vg vm : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf vs vg vm : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va) && (!(ve || vf))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vc vd ve vf vs vg vm : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va) && (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, by decide⟩

theorem r1_probe2_excluded (va vb vc vd ve vf vs vg vm : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va) && ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm; decide +kernel)

-- Round 2. Set the frame premise to ¬x.

theorem r2_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx)) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx)) && (!(ve || vf))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx)) && (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r2_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx)) && ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 3. Set the self premise to s.

theorem r3_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs) && (!(ve || vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

theorem r3_probe1_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs) && (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r3_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs) && ((vs && vg) && (!(ve ||
      vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 4. Test the goal m.

theorem r4_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs) && (!vm)) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r4_original_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs) && (!(ve || vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

theorem r4_probe1_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs) && (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r4_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs) && ((vs && vg) && (!(ve ||
      vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 5. Set the unique premise to ¬(a ∧ b) ∧ ¬(c ∧ d).

theorem r5_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd)))) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd)))) && (!vm)) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r5_original_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd)))) && (!(ve || vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

theorem r5_probe1_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd)))) && (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r5_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd)))) && ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 6. Set the rotation premise to ¬c.

theorem r6_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd))) && (!vc)) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd))) && (!vc)) && (!vm)) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r6_original_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd))) && (!vc)) && (!(ve || vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

theorem r6_probe1_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd))) && (!vc)) && (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r6_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd))) && (!vc)) && ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 7. Test the goal (e ∨ f) ∧ ¬m.

theorem r7_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd))) && (!vc)) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r7_conclusion_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd))) && (!vc)) && (!((ve || vf) && (!vm)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

theorem r7_original_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd))) && (!vc)) && (!(ve || vf))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

theorem r7_probe1_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd))) && (!vc)) && (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, true, false, true, true, false, false, by decide⟩

theorem r7_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && vs && ((!(va && vb)) && (!(vc &&
      vd))) && (!vc)) && ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 8. Remove the self premise.

theorem r8_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      (!vc)) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      (!vc)) && (!((ve || vf) && (!vm)))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r8_original_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      (!vc)) && (!(ve || vf))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r8_probe1_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      (!vc)) && (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r8_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      (!vc)) && ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 9. Remove the rotation premise.

theorem r9_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd)))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd)))) &&
      (!((ve || vf) && (!vm)))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r9_original_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd)))) &&
      (!(ve || vf))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r9_probe1_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd)))) &&
      (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r9_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd)))) &&
      ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 10. Test the goal m.

theorem r10_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd)))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd)))) &&
      (!vm)) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r10_original_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd)))) &&
      (!(ve || vf))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r10_probe1_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd)))) &&
      (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, false, false, false, true, false, false, by decide⟩

theorem r10_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd)))) &&
      ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 11. Set the persistence premise to a → c.

theorem r11_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      ((!va) || vc)) = true := by
  exact ⟨true, false, true, false, false, false, false, true, true, false, by decide⟩

theorem r11_conclusion_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      ((!va) || vc)) && (!vm)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

theorem r11_original_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      ((!va) || vc)) && (!(ve || vf))) = true := by
  exact ⟨true, false, true, false, false, false, false, true, true, false, by decide⟩

theorem r11_probe1_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      ((!va) || vc)) && (vg && (!vm))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

theorem r11_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      ((!va) || vc)) && ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 12. Test the goal (m ∧ (s → (e ∨ f))).

theorem r12_premises_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      ((!va) || vc)) = true := by
  exact ⟨true, false, true, false, false, false, false, true, true, false, by decide⟩

theorem r12_conclusion_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      ((!va) || vc)) && (!(vm && ((!vs) || (ve || vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

theorem r12_original_witness : ∃ va vb vc vd ve vf vs vg vm vx : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      ((!va) || vc)) && (!(ve || vf))) = true := by
  exact ⟨true, false, true, false, false, false, false, true, true, false, by decide⟩

theorem r12_probe1_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      ((!va) || vc)) && (vg && (!vm))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

theorem r12_probe2_excluded (va vb vc vd ve vf vs vg vm vx : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && (!vx) && ((!(va && vb)) && (!(vc && vd))) &&
      ((!va) || vc)) && ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm vx; decide +kernel)

-- Round 13. Remove the frame premise.

theorem r13_premises_witness : ∃ va vb vc vd ve vf vs vg vm : Bool,
    ((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && ((!(va && vb)) && (!(vc && vd))) && ((!va) ||
      vc)) = true := by
  exact ⟨true, false, true, false, false, false, false, true, true, by decide⟩

theorem r13_conclusion_excluded (va vb vc vd ve vf vs vg vm : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && ((!(va && vb)) && (!(vc && vd))) && ((!va) ||
      vc)) && (!(vm && ((!vs) || (ve || vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm; decide +kernel)

theorem r13_original_witness : ∃ va vb vc vd ve vf vs vg vm : Bool,
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && ((!(va && vb)) && (!(vc && vd))) && ((!va) ||
      vc)) && (!(ve || vf))) = true := by
  exact ⟨true, false, true, false, false, false, false, true, true, by decide⟩

theorem r13_probe1_excluded (va vb vc vd ve vf vs vg vm : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && ((!(va && vb)) && (!(vc && vd))) && ((!va) ||
      vc)) && (vg && (!vm))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm; decide +kernel)

theorem r13_probe2_excluded (va vb vc vd ve vf vs vg vm : Bool) :
    (((vg == (((va || vb) && (vc || vd)) && ((!vs) || (ve || vf)))) && (vm == ((va &&
      vc) || (vb && vd))) && vg && va && ((!(va && vb)) && (!(vc && vd))) && ((!va) ||
      vc)) && ((vs && vg) && (!(ve || vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vs vg vm; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ ve vf : Bool,
    ((ve || vf)) = true := by
  exact ⟨true, false, by decide⟩

theorem p1_for_p1_possible : ∃ vg vm : Bool,
    ((vg && (!vm))) = true := by
  exact ⟨true, false, by decide⟩

theorem p2_possible : ∃ ve vf vs vg : Bool,
    ((!((vs && vg) && (!(ve || vf))))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ ve vf vg vm : Bool,
    ((ve || vf) && (vg && (!vm))) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem g_p2_possible : ∃ ve vf vs vg : Bool,
    ((ve || vf) && (!((vs && vg) && (!(ve || vf))))) = true := by
  exact ⟨true, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ ve vf vs vg vm : Bool,
    ((!((vs && vg) && (!(ve || vf)))) && (vg && (!vm))) = true := by
  exact ⟨false, false, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ ve vf vs vg vm : Bool,
    ((ve || vf) && (!((vs && vg) && (!(ve || vf)))) && (vg && (!vm))) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

end Philosophy.Tests.Boolean.Existence
