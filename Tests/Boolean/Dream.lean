module

import Init

/-!
# Descartes · The dream argument

Can discussing an obvious misperception bring a perfect dream into play?

Start with two waking hearths, a newly mentioned fireless scene visibly unlike them, and one
fireless dream. Actual truth and belief persist. Only the dream could be a matching error.

## Boolean variables

* `va` — unlike scene attended
* `vr` — unlike scene resembles the dream in a salient respect
* `vs` — dream directly discussed
* `vv` — dream relevant
* `vm` — dream matches original appearance
* `vd` — new tactile evidence distinguishes dream
* `ve` — dream matches full evidence
* `vf` — fire attribution survives

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* topic — `a ∧ ¬s`
* appearance — `m`
* evidence — `e ↔ m`
* relevance — `v ↔ s`
* test — `f ↔ ¬(v ∧ e)`

Initial goal G — `f`

* P1 (allow) — `(¬s ∧ (a ∧ r)) ∧ (e ∧ ¬f)`
* P2 (forbid) — `(s ∧ e) ∧ f`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Dream

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vs vv vm ve vf : Bool,
    ((va && (!vs)) && vm && (ve == vm) && (vv == vs) && (vf == (!(vv && ve)))) = true := by
  exact ⟨true, false, false, true, true, true, by decide⟩

theorem r0_conclusion_excluded (va vs vv vm ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == vm) && (vv == vs) && (vf == (!(vv && ve)))) &&
      (!vf)) = false := by
  first
  | grind
  | (revert va vs vv vm ve vf; decide +kernel)

theorem r0_probe1_excluded (va vr vs vv vm ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == vm) && (vv == vs) && (vf == (!(vv && ve)))) &&
      (((!vs) && (va && vr)) && (ve && (!vf)))) = false := by
  first
  | grind
  | (revert va vr vs vv vm ve vf; decide +kernel)

theorem r0_probe2_excluded (va vs vv vm ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == vm) && (vv == vs) && (vf == (!(vv && ve)))) &&
      ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vs vv vm ve vf; decide +kernel)

-- Round 1. Set the similarity premise to r.

theorem r1_premises_witness : ∃ va vr vs vv vm ve vf : Bool,
    ((va && (!vs)) && vm && (ve == vm) && (vv == vs) && (vf == (!(vv && ve))) && vr) = true := by
  exact ⟨true, true, false, false, true, true, true, by decide⟩

theorem r1_conclusion_excluded (va vr vs vv vm ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == vm) && (vv == vs) && (vf == (!(vv && ve))) && vr)
      && (!vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm ve vf; decide +kernel)

theorem r1_probe1_excluded (va vr vs vv vm ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == vm) && (vv == vs) && (vf == (!(vv && ve))) && vr)
      && (((!vs) && (va && vr)) && (ve && (!vf)))) = false := by
  first
  | grind
  | (revert va vr vs vv vm ve vf; decide +kernel)

theorem r1_probe2_excluded (va vr vs vv vm ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == vm) && (vv == vs) && (vf == (!(vv && ve))) && vr)
      && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm ve vf; decide +kernel)

-- Round 2. Set the relevance premise to v ↔ (s ∨ (a ∧ r)).

theorem r2_premises_witness : ∃ va vr vs vv vm ve vf : Bool,
    ((va && (!vs)) && vm && (ve == vm) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve))) && vr) = true := by
  exact ⟨true, true, false, true, true, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vr vs vv vm ve vf : Bool,
    (((va && (!vs)) && vm && (ve == vm) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve))) && vr) && (!vf)) = true := by
  exact ⟨true, true, false, true, true, true, false, by decide⟩

theorem r2_probe1_witness : ∃ va vr vs vv vm ve vf : Bool,
    (((va && (!vs)) && vm && (ve == vm) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve))) && vr) && (((!vs) && (va && vr)) && (ve && (!vf)))) = true := by
  exact ⟨true, true, false, true, true, true, false, by decide⟩

theorem r2_probe2_excluded (va vr vs vv vm ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == vm) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve))) && vr) && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm ve vf; decide +kernel)

-- Round 3. Set the evidence premise to e ↔ (m ∧ ¬d).

theorem r3_premises_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve))) && vr) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vr) && (!vf)) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem r3_probe1_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vr) && (((!vs) && (va && vr)) && (ve && (!vf)))) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem r3_probe2_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vr) && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

-- Round 4. Set the sensation premise to d.

theorem r4_premises_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve))) && vr && vd) = true := by
  exact ⟨true, true, false, true, true, true, false, true, by decide⟩

theorem r4_conclusion_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vr && vd) && (!vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r4_probe1_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vr && vd) && (((!vs) && (va && vr)) && (ve && (!vf)))) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r4_probe2_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vr && vd) && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

-- Round 5. Test the goal ¬v.

theorem r5_premises_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve))) && vr && vd) = true := by
  exact ⟨true, true, false, true, true, true, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vr && vd) && (!(!vv))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, by decide⟩

theorem r5_original_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vr && vd) && (!vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r5_probe1_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vr && vd) && (((!vs) && (va && vr)) && (ve && (!vf)))) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r5_probe2_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vr && vd) && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

-- Round 6. Remove the similarity premise.

theorem r6_premises_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve))) && vd) = true := by
  exact ⟨true, false, false, false, true, true, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vd) && (!(!vv))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, by decide⟩

theorem r6_original_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vd) && (!vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r6_probe1_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vd) && (((!vs) && (va && vr)) && (ve && (!vf)))) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r6_probe2_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && (!vs)) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) &&
      (vf == (!(vv && ve))) && vd) && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

-- Round 7. Set the topic premise to a ∧ s.

theorem r7_premises_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf ==
      (!(vv && ve))) && vd) = true := by
  exact ⟨true, false, true, true, true, true, false, true, by decide⟩

theorem r7_conclusion_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve))) && vd) && (!(!vv))) = true := by
  exact ⟨true, false, true, true, true, true, false, true, by decide⟩

theorem r7_original_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve))) && vd) && (!vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r7_probe1_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve))) && vd) && (((!vs) && (va && vr)) && (ve && (!vf)))) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r7_probe2_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve))) && vd) && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

-- Round 8. Remove the sensation premise.

theorem r8_premises_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf ==
      (!(vv && ve)))) = true := by
  exact ⟨true, false, true, true, true, false, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve)))) && (!(!vv))) = true := by
  exact ⟨true, false, true, true, true, false, true, false, by decide⟩

theorem r8_original_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve)))) && (!vf)) = true := by
  exact ⟨true, false, true, true, true, false, true, false, by decide⟩

theorem r8_probe1_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve)))) && (((!vs) && (va && vr)) && (ve && (!vf)))) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r8_probe2_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve)))) && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

-- Round 9. Test the goal f ↔ d.

theorem r9_premises_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf ==
      (!(vv && ve)))) = true := by
  exact ⟨true, false, true, true, true, false, true, false, by decide⟩

theorem r9_conclusion_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve)))) && (!(vf == vd))) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r9_original_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve)))) && (!vf)) = true := by
  exact ⟨true, false, true, true, true, false, true, false, by decide⟩

theorem r9_probe1_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve)))) && (((!vs) && (va && vr)) && (ve && (!vf)))) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r9_probe2_excluded (va vr vs vv vm vd ve vf : Bool) :
    (((va && vs) && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf
      == (!(vv && ve)))) && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

-- Round 10. Set the topic premise to a.

theorem r10_premises_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    (va && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve)))) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve)))) && (!(vf == vd))) = true := by
  exact ⟨true, false, false, false, true, false, true, true, by decide⟩

theorem r10_original_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve)))) && (!vf)) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem r10_probe1_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve)))) && (((!vs) && (va && vr)) && (ve && (!vf)))) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem r10_probe2_excluded (va vr vs vv vm vd ve vf : Bool) :
    ((va && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve)))) && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

-- Round 11. Test the goal ¬f ↔ ((s ∨ r) ∧ ¬d).

theorem r11_premises_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    (va && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve)))) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem r11_conclusion_excluded (va vr vs vv vm vd ve vf : Bool) :
    ((va && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve)))) && (!((!vf) == ((vs || vr) && (!vd))))) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

theorem r11_original_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve)))) && (!vf)) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem r11_probe1_witness : ∃ va vr vs vv vm vd ve vf : Bool,
    ((va && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve)))) && (((!vs) && (va && vr)) && (ve && (!vf)))) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem r11_probe2_excluded (va vr vs vv vm vd ve vf : Bool) :
    ((va && vm && (ve == (vm && (!vd))) && (vv == (vs || (va && vr))) && (vf == (!(vv
      && ve)))) && ((vs && ve) && vf)) = false := by
  first
  | grind
  | (revert va vr vs vv vm vd ve vf; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vf : Bool,
    (vf) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ va vr vs ve vf : Bool,
    ((((!vs) && (va && vr)) && (ve && (!vf)))) = true := by
  exact ⟨true, true, false, true, false, by decide⟩

theorem p2_possible : ∃ vs ve vf : Bool,
    ((!((vs && ve) && vf))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vr vs ve vf : Bool) :
    (vf && (((!vs) && (va && vr)) && (ve && (!vf)))) = false := by
  first
  | grind
  | (revert va vr vs ve vf; decide +kernel)

theorem g_p2_possible : ∃ vs ve vf : Bool,
    (vf && (!((vs && ve) && vf))) = true := by
  exact ⟨false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vr vs ve vf : Bool,
    ((!((vs && ve) && vf)) && (((!vs) && (va && vr)) && (ve && (!vf)))) = true := by
  exact ⟨true, true, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vr vs ve vf : Bool) :
    (vf && (!((vs && ve) && vf)) && (((!vs) && (va && vr)) && (ve && (!vf)))) = false := by
  first
  | grind
  | (revert va vr vs ve vf; decide +kernel)

end Philosophy.Tests.Boolean.Dream
