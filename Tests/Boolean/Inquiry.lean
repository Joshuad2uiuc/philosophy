module

import Init

/-!
# Plato · Meno’s paradox of inquiry

Can a learner recognize an answer after the teacher switches codes?

A straight teacher answers truthfully and an inverted teacher reverses both replies. A known
true reference question anchors the code. A row tests one plan on one binary target, leaving
understanding and recollection open.

## Boolean variables

* `vt` — target true
* `vo` — old code straight
* `vc` — current code straight
* `va` — initial reference reply yes
* `vr` — repeated reference reply yes
* `vs` — target reply yes
* `vd` — learner returns yes
* `vm` — repeat simultaneous with target

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* reference — `(a ↔ o)`
* signal — `(s ↔ (c ↔ t))`
* stable — `(o ↔ c)`
* decode — `(d ↔ (s ↔ a))`

Initial goal G — `(d ↔ t)`

* P1 (allow) — `o ∧ ¬c ∧ a ∧ r ∧ ¬m ∧ t ∧ ¬s`
* P2 (forbid) — `m ∧ ¬c ∧ ¬r ∧ t ∧ ¬s ∧ ¬d`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Inquiry

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vt vo vc va vs vd : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vo == vc) && (vd == (vs == va))) = true := by
  exact ⟨false, true, true, true, false, false, by decide⟩

theorem r0_conclusion_excluded (vt vo vc va vs vd : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vo == vc) && (vd == (vs == va))) && (!(vd
      == vt))) = false := by
  first
  | grind
  | (revert vt vo vc va vs vd; decide +kernel)

theorem r0_probe1_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vo == vc) && (vd == (vs == va))) &&
      ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r0_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vo == vc) && (vd == (vs == va))) && (((((vm
      && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 1. Remove the stable premise.

theorem r1_premises_witness : ∃ vt vo vc va vs vd : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == va))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vt vo vc va vs vd : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == va))) && (!(vd == vt))) = true := by
  exact ⟨true, true, false, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == va))) && ((((((vo && (!vc)) &&
      va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r1_probe2_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == va))) && (((((vm && (!vc)) &&
      (!vr)) && vt) && (!vs)) && (!vd))) = true := by
  exact ⟨true, true, false, true, false, false, false, true, by decide⟩

-- Round 2. Set the repeat premise to (¬m → (r ↔ a)).

theorem r2_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == va)) && ((!(!vm)) || (vr ==
      va))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == va)) && ((!(!vm)) || (vr ==
      va))) && (!(vd == vt))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == va)) && ((!(!vm)) || (vr ==
      va))) && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r2_probe2_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == va)) && ((!(!vm)) || (vr ==
      va))) && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = true := by
  exact ⟨true, true, false, true, false, false, false, true, by decide⟩

-- Round 3. Set the decode premise to (d ↔ (s ↔ (a ∧ r))).

theorem r3_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (va && vr))) && ((!(!vm)) ||
      (vr == va))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == (va && vr))) && ((!(!vm)) ||
      (vr == va))) && (!(vd == vt))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == (va && vr))) && ((!(!vm)) ||
      (vr == va))) && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r3_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == (va && vr))) && ((!(!vm)) ||
      (vr == va))) && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 4. Set the repeat premise to (r ↔ c).

theorem r4_premises_witness : ∃ vt vo vc va vr vs vd : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (va && vr))) && (vr == vc)) = true := by
  exact ⟨false, true, true, true, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vt vo vc va vr vs vd : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == (va && vr))) && (vr == vc)) &&
      (!(vd == vt))) = true := by
  exact ⟨true, false, true, false, true, true, false, by decide⟩

theorem r4_probe1_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == (va && vr))) && (vr == vc)) &&
      ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r4_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == (va && vr))) && (vr == vc)) &&
      (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 5. Set the decode premise to (d ↔ (s ↔ r)).

theorem r5_premises_witness : ∃ vt vo vc va vr vs vd : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (vr == vc)) = true := by
  exact ⟨false, false, true, false, true, false, false, by decide⟩

theorem r5_conclusion_excluded (vt vo vc va vr vs vd : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (vr == vc)) && (!(vd
      == vt))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd; decide +kernel)

theorem r5_probe1_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (vr == vc)) &&
      ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r5_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (vr == vc)) && (((((vm
      && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 6. Test the goal ((d ↔ t) ∧ (s ↔ t)).

theorem r6_premises_witness : ∃ vt vo vc va vr vs vd : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (vr == vc)) = true := by
  exact ⟨false, false, true, false, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vt vo vc va vr vs vd : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (vr == vc)) && (!((vd
      == vt) && (vs == vt)))) = true := by
  exact ⟨false, false, false, false, false, true, false, by decide⟩

theorem r6_original_excluded (vt vo vc va vr vs vd : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (vr == vc)) && (!(vd
      == vt))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd; decide +kernel)

theorem r6_probe1_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (vr == vc)) &&
      ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r6_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (vr == vc)) && (((((vm
      && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 7. Set the repeat premise to (m → (r ↔ c)).

theorem r7_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc)))
      && (!((vd == vt) && (vs == vt)))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r7_original_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc)))
      && (!(vd == vt))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r7_probe1_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc)))
      && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r7_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc)))
      && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 8. Test the goal (d ↔ t).

theorem r8_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc)))
      && (!(vd == vt))) = true := by
  exact ⟨true, false, false, false, true, false, false, false, by decide⟩

theorem r8_probe1_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc)))
      && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r8_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc)))
      && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 9. Set the timing premise to m.

theorem r9_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc))
      && vm) = true := by
  exact ⟨false, false, true, false, true, false, false, true, by decide⟩

theorem r9_conclusion_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc))
      && vm) && (!(vd == vt))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r9_probe1_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc))
      && vm) && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r9_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || (vr == vc))
      && vm) && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 10. Set the repeat premise to (m → ((r ↔ c) ∨ (r ↔ o))).

theorem r10_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || ((vr == vc)
      || (vr == vo))) && vm) = true := by
  exact ⟨false, false, true, false, true, false, false, true, by decide⟩

theorem r10_conclusion_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || ((vr == vc)
      || (vr == vo))) && vm) && (!(vd == vt))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r10_probe1_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || ((vr == vc)
      || (vr == vo))) && vm) && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) &&
      (!vs))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r10_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || ((vr == vc)
      || (vr == vo))) && vm) && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) &&
      (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 11. Test the goal ((o ↔ c) → (d ↔ t)).

theorem r11_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || ((vr == vc)
      || (vr == vo))) && vm) = true := by
  exact ⟨false, false, true, false, true, false, false, true, by decide⟩

theorem r11_conclusion_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || ((vr == vc)
      || (vr == vo))) && vm) && (!((!(vo == vc)) || (vd == vt)))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r11_original_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || ((vr == vc)
      || (vr == vo))) && vm) && (!(vd == vt))) = true := by
  exact ⟨true, true, false, true, true, false, false, true, by decide⟩

theorem r11_probe1_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || ((vr == vc)
      || (vr == vo))) && vm) && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) &&
      (!vs))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r11_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((!vm) || ((vr == vc)
      || (vr == vo))) && vm) && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) &&
      (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 12. Set the repeat premise to ((r ↔ c) ∨ (¬m ∧ (r ↔ o))).

theorem r12_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo))) && vm) = true := by
  exact ⟨false, false, true, false, true, false, false, true, by decide⟩

theorem r12_conclusion_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo))) && vm) && (!((!(vo == vc)) || (vd == vt)))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r12_original_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo))) && vm) && (!(vd == vt))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r12_probe1_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo))) && vm) && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) &&
      (!vs))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r12_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo))) && vm) && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) &&
      (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 13. Test the goal ((d ↔ t) ∧ ((o ↔ c) ↔ (a ↔ r))).

theorem r13_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo))) && vm) = true := by
  exact ⟨false, false, true, false, true, false, false, true, by decide⟩

theorem r13_conclusion_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo))) && vm) && (!((vd == vt) && ((vo == vc) == (va == vr))))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r13_original_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo))) && vm) && (!(vd == vt))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r13_probe1_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo))) && vm) && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) &&
      (!vs))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r13_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo))) && vm) && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) &&
      (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 14. Remove the timing premise.

theorem r14_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo)))) = true := by
  exact ⟨false, false, true, false, true, false, false, false, by decide⟩

theorem r14_conclusion_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo)))) && (!((vd == vt) && ((vo == vc) == (va == vr))))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r14_original_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo)))) && (!(vd == vt))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r14_probe1_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo)))) && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r14_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo)))) && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Round 15. Test the goal (m → ((d ↔ t) ∧ ((o ↔ c) ↔ (a ↔ r)))).

theorem r15_premises_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo)))) = true := by
  exact ⟨false, false, true, false, true, false, false, false, by decide⟩

theorem r15_conclusion_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo)))) && (!((!vm) || ((vd == vt) && ((vo == vc) == (va == vr)))))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem r15_original_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo)))) && (!(vd == vt))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r15_probe1_witness : ∃ vt vo vc va vr vs vd vm : Bool,
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo)))) && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem r15_probe2_excluded (vt vo vc va vr vs vd vm : Bool) :
    (((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && ((vr == vc) || ((!vm)
      && (vr == vo)))) && (((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vt vd : Bool,
    ((vd == vt)) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vt vo vc va vr vs vm : Bool,
    (((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, false, by decide⟩

theorem p2_possible : ∃ vt vc vr vs vd vm : Bool,
    ((!(((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd)))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((vd == vt) && ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem g_p2_possible : ∃ vt vc vr vs vd vm : Bool,
    ((vd == vt) && (!(((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd)))) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((!(((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) && ((((((vo && (!vc))
      && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((vd == vt) && (!(((((vm && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) &&
      ((((((vo && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

-- Combined premises using round 15 as the reference. Test G and the raw probe patterns.
-- reference — (a ↔ o)
-- signal — (s ↔ (c ↔ t))
-- decode — d ↔ (s ↔ (r ↔ m))
-- repeat — (m → (r ↔ c)) ∧ (¬m → (r ↔ a))
-- schedule — ¬m → ¬(o ↔ c)

theorem combined_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && (((!vm) || (vr
      == vc)) && ((!(!vm)) || (vr == va))) && ((!(!vm)) || (!(vo == vc)))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem combined_failure_impossible (vt vo vc va vr vs vd vm : Bool) :
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && (((!vm) || (vr
      == vc)) && ((!(!vm)) || (vr == va))) && ((!(!vm)) || (!(vo == vc))) && (!(vd ==
      vt))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

theorem combined_p1_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && (((!vm) || (vr
      == vc)) && ((!(!vm)) || (vr == va))) && ((!(!vm)) || (!(vo == vc))) && ((((((vo
      && (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem combined_p2_impossible (vt vo vc va vr vs vd vm : Bool) :
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && (((!vm) || (vr
      == vc)) && ((!(!vm)) || (vr == va))) && ((!(!vm)) || (!(vo == vc))) && (((((vm
      && (!vc)) && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Reversion 1. Restore decode to (d ↔ (s ↔ r)). Keep the other combined premises.

theorem revert1_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (((!vm) || (vr == vc))
      && ((!(!vm)) || (vr == va))) && ((!(!vm)) || (!(vo == vc)))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem revert1_failure_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (((!vm) || (vr == vc))
      && ((!(!vm)) || (vr == va))) && ((!(!vm)) || (!(vo == vc))) && (!(vd == vt))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem revert1_p1_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (((!vm) || (vr == vc))
      && ((!(!vm)) || (vr == va))) && ((!(!vm)) || (!(vo == vc))) && ((((((vo &&
      (!vc)) && va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, false, false, by decide⟩

theorem revert1_p2_impossible (vt vo vc va vr vs vd vm : Bool) :
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == vr)) && (((!vm) || (vr == vc))
      && ((!(!vm)) || (vr == va))) && ((!(!vm)) || (!(vo == vc))) && (((((vm && (!vc))
      && (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Reversion 2. Restore repeat to ((r ↔ c) ∨ (¬m ∧ (r ↔ o))). Keep the other combined premises.

theorem revert2_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && ((vr == vc) ||
      ((!vm) && (vr == vo))) && ((!(!vm)) || (!(vo == vc)))) = true := by
  exact ⟨false, false, true, false, false, false, false, false, by decide⟩

theorem revert2_failure_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && ((vr == vc) ||
      ((!vm) && (vr == vo))) && ((!(!vm)) || (!(vo == vc))) && (!(vd == vt))) = true := by
  exact ⟨true, true, false, true, false, false, false, false, by decide⟩

theorem revert2_p1_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && ((vr == vc) ||
      ((!vm) && (vr == vo))) && ((!(!vm)) || (!(vo == vc))) && ((((((vo && (!vc)) &&
      va) && vr) && (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem revert2_p2_impossible (vt vo vc va vr vs vd vm : Bool) :
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && ((vr == vc) ||
      ((!vm) && (vr == vo))) && ((!(!vm)) || (!(vo == vc))) && (((((vm && (!vc)) &&
      (!vr)) && vt) && (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

-- Reversion 3. Remove schedule. Keep the other combined premises.

theorem revert3_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && (((!vm) || (vr
      == vc)) && ((!(!vm)) || (vr == va)))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem revert3_failure_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && (((!vm) || (vr
      == vc)) && ((!(!vm)) || (vr == va))) && (!(vd == vt))) = true := by
  exact ⟨true, false, false, false, false, false, false, false, by decide⟩

theorem revert3_p1_possible : ∃ vt vo vc va vr vs vd vm : Bool,
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && (((!vm) || (vr
      == vc)) && ((!(!vm)) || (vr == va))) && ((((((vo && (!vc)) && va) && vr) &&
      (!vm)) && vt) && (!vs))) = true := by
  exact ⟨true, true, false, true, true, false, true, false, by decide⟩

theorem revert3_p2_impossible (vt vo vc va vr vs vd vm : Bool) :
    ((va == vo) && (vs == (vc == vt)) && (vd == (vs == (vr == vm))) && (((!vm) || (vr
      == vc)) && ((!(!vm)) || (vr == va))) && (((((vm && (!vc)) && (!vr)) && vt) &&
      (!vs)) && (!vd))) = false := by
  first
  | grind
  | (revert vt vo vc va vr vs vd vm; decide +kernel)

end Philosophy.Tests.Boolean.Inquiry
