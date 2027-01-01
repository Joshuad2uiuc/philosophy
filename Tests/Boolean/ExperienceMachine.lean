module

import Init

/-!
# Nozick · The experience machine

Does the real book matter because I wrote it?

One chooser compares real authorship, receipt of another’s real book and simulated authorship
with matched felt histories. Continuity means genuine causal links to earlier memories. Either
only the author has it or all three share it. Only strict pairwise advantages from listed
sources count, without offsetting costs.

## Boolean variables

* `va` — values personal authorship
* `vb` — values a real book
* `vm` — values continuity
* `vc` — only the real author has continuous memories
* `vp` — author beats simulation
* `vq` — recipient beats simulation
* `vr` — author beats recipient
* `vf` — wording favors authors over recipients

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* main — `p ↔ ((a ∨ b) ∨ (m ∧ c))`
* control — `q ↔ b`
* contrast — `r ↔ ((a ∨ (m ∧ c)) ∨ f)`
* response — `p`

Initial goal G — `a`

* P1 (allow) — `(p ∧ q) ∧ (¬a ∧ ¬r)`
* P2 (forbid) — `(r ∧ ¬a) ∧ (¬c ∧ ¬f)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ExperienceMachine

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp) = true := by
  exact ⟨false, true, false, false, true, true, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp) && (!va)) = true := by
  exact ⟨false, true, false, false, true, true, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp) && ((vp && vq) && ((!va) && (!vr)))) = true := by
  exact ⟨false, true, false, false, true, true, false, false, by decide⟩

theorem r0_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Round 1. Set the wording premise to ¬f.

theorem r1_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp && (!vf)) = true := by
  exact ⟨false, true, false, false, true, true, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf)) && (!va)) = true := by
  exact ⟨false, true, false, false, true, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf)) && ((vp && vq) && ((!va) && (!vr)))) = true := by
  exact ⟨false, true, false, false, true, true, false, false, by decide⟩

theorem r1_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf)) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Round 2. Set the recipient premise to ¬q.

theorem r2_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp && (!vf) && (!vq)) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && (!vq)) && (!va)) = true := by
  exact ⟨false, false, true, true, true, false, true, false, by decide⟩

theorem r2_probe1_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && (!vq)) && ((vp && vq) && ((!va) && (!vr)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r2_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && (!vq)) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Round 3. Set the memory premise to c.

theorem r3_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp && (!vf) && (!vq) && vc) = true := by
  exact ⟨true, false, false, true, true, false, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && (!vq) && vc) && (!va)) = true := by
  exact ⟨false, false, true, true, true, false, true, false, by decide⟩

theorem r3_probe1_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && (!vq) && vc) && ((vp && vq) && ((!va) && (!vr)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r3_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && (!vq) && vc) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Round 4. Test the goal a ∨ m.

theorem r4_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp && (!vf) && (!vq) && vc) = true := by
  exact ⟨true, false, false, true, true, false, true, false, by decide⟩

theorem r4_conclusion_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && (!vq) && vc) && (!(va || vm))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r4_original_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && (!vq) && vc) && (!va)) = true := by
  exact ⟨false, false, true, true, true, false, true, false, by decide⟩

theorem r4_probe1_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && (!vq) && vc) && ((vp && vq) && ((!va) && (!vr)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r4_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && (!vq) && vc) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Round 5. Remove the recipient premise.

theorem r5_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp && (!vf) && vc) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && vc) && (!(va || vm))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r5_original_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && vc) && (!va)) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r5_probe1_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && vc) && ((vp && vq) && ((!va) && (!vr)))) = true := by
  exact ⟨false, true, false, true, true, true, false, false, by decide⟩

theorem r5_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && vc) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Round 6. Set the direct premise to r.

theorem r6_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp && (!vf) && vc && vr) = true := by
  exact ⟨true, false, false, true, true, false, true, false, by decide⟩

theorem r6_conclusion_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && vc && vr) && (!(va || vm))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r6_original_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && vc && vr) && (!va)) = true := by
  exact ⟨false, false, true, true, true, false, true, false, by decide⟩

theorem r6_probe1_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && vc && vr) && ((vp && vq) && ((!va) && (!vr)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r6_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vf) && vc && vr) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Round 7. Remove the wording premise.

theorem r7_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp && vc && vr) = true := by
  exact ⟨true, false, false, true, true, false, true, false, by decide⟩

theorem r7_conclusion_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && vc && vr) && (!(va || vm))) = true := by
  exact ⟨false, true, false, true, true, true, true, true, by decide⟩

theorem r7_original_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && vc && vr) && (!va)) = true := by
  exact ⟨false, false, true, true, true, false, true, false, by decide⟩

theorem r7_probe1_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && vc && vr) && ((vp && vq) && ((!va) && (!vr)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r7_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && vc && vr) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Round 8. Set the memory premise to ¬c.

theorem r8_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp && (!vc) && vr) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vc) && vr) && (!(va || vm))) = true := by
  exact ⟨false, true, false, false, true, true, true, true, by decide⟩

theorem r8_original_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vc) && vr) && (!va)) = true := by
  exact ⟨false, true, false, false, true, true, true, true, by decide⟩

theorem r8_probe1_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vc) && vr) && ((vp && vq) && ((!va) && (!vr)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r8_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vc) && vr) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Round 9. Test the goal a.

theorem r9_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp && (!vc) && vr) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vc) && vr) && (!va)) = true := by
  exact ⟨false, true, false, false, true, true, true, true, by decide⟩

theorem r9_probe1_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vc) && vr) && ((vp && vq) && ((!va) && (!vr)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r9_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vc) && vr) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Round 10. Set the wording premise to ¬f.

theorem r10_premises_witness : ∃ va vb vm vc vp vq vr vf : Bool,
    ((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc)) ||
      vf)) && vp && (!vc) && vr && (!vf)) = true := by
  exact ⟨true, false, false, false, true, false, true, false, by decide⟩

theorem r10_conclusion_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vc) && vr && (!vf)) && (!va)) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r10_probe1_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vc) && vr && (!vf)) && ((vp && vq) && ((!va) && (!vr)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

theorem r10_probe2_excluded (va vb vm vc vp vq vr vf : Bool) :
    (((vp == ((va || vb) || (vm && vc))) && (vq == vb) && (vr == ((va || (vm && vc))
      || vf)) && vp && (!vc) && vr && (!vf)) && ((vr && (!va)) && ((!vc) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vm vc vp vq vr vf; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va : Bool,
    (va) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ va vp vq vr : Bool,
    (((vp && vq) && ((!va) && (!vr)))) = true := by
  exact ⟨false, true, true, false, by decide⟩

theorem p2_possible : ∃ va vc vr vf : Bool,
    ((!((vr && (!va)) && ((!vc) && (!vf))))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (va vp vq vr : Bool) :
    (va && ((vp && vq) && ((!va) && (!vr)))) = false := by
  first
  | grind
  | (revert va vp vq vr; decide +kernel)

theorem g_p2_possible : ∃ va vc vr vf : Bool,
    (va && (!((vr && (!va)) && ((!vc) && (!vf))))) = true := by
  exact ⟨true, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vc vp vq vr vf : Bool,
    ((!((vr && (!va)) && ((!vc) && (!vf)))) && ((vp && vq) && ((!va) && (!vr)))) = true := by
  exact ⟨false, false, true, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (va vc vp vq vr vf : Bool) :
    (va && (!((vr && (!va)) && ((!vc) && (!vf)))) && ((vp && vq) && ((!va) && (!vr)))) = false := by
  first
  | grind
  | (revert va vc vp vq vr vf; decide +kernel)

end Philosophy.Tests.Boolean.ExperienceMachine
