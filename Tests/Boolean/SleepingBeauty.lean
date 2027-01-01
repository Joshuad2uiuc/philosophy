module

import Init

/-!
# Elga and Lewis · Sleeping Beauty

Which promises make the two waking purchases a sure loss?

Sunday stake 15 returns 30 on Tails. Each paid waking purchase costs 10 and returns 20 on Heads.
Monday's purchase decision is the same on either coin outcome. Tuesday exists only on Tails. No
probabilities are assigned to waking.

## Boolean variables

* `vs` — Sunday stake placed
* `vm` — Monday ticket purchased
* `vt` — Tuesday ticket purchased if offered
* `vd` — second purchase charged separately
* `vh` — net loss on Heads
* `vl` — net loss on Tails
* `vp` — package approved in advance
* `vf` — each waking offer accepted in isolation
* `vv` — package veto available

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* heads — `h ↔ s`
* tails — `l ↔ ((s ∧ ((m ∧ t) ∧ d)) ∨ (¬s ∧ (m ∨ t)))`
* initial — `s`
* offers — `f`
* payment — `d`

Initial goal G — `h ∧ l`

* P1 (allow) — `((s ∧ f) ∧ ¬p) ∧ (m ∧ t)`
* P2 (forbid) — `¬d ∧ (h ∧ l)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.SleepingBeauty

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vs vm vt vd vh vl vf : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && vd) = true := by
  exact ⟨true, false, false, true, true, false, true, by decide⟩

theorem r0_conclusion_witness : ∃ vs vm vt vd vh vl vf : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd) && (!(vh && vl))) = true := by
  exact ⟨true, false, false, true, true, false, true, by decide⟩

theorem r0_probe1_witness : ∃ vs vm vt vd vh vl vp vf : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r0_probe2_excluded (vs vm vt vd vh vl vf : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vf; decide +kernel)

-- Round 1. Set the bind premise to f → m.

theorem r1_premises_witness : ∃ vs vm vt vd vh vl vf : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && vd && ((!vf) || vm)) = true := by
  exact ⟨true, true, false, true, true, false, true, by decide⟩

theorem r1_conclusion_witness : ∃ vs vm vt vd vh vl vf : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || vm)) && (!(vh && vl))) = true := by
  exact ⟨true, true, false, true, true, false, true, by decide⟩

theorem r1_probe1_witness : ∃ vs vm vt vd vh vl vp vf : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || vm)) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r1_probe2_excluded (vs vm vt vd vh vl vf : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || vm)) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vf; decide +kernel)

-- Round 2. Set the bind premise to f → (m ∧ t).

theorem r2_premises_witness : ∃ vs vm vt vd vh vl vf : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && vd && ((!vf) || (vm && vt))) = true := by
  exact ⟨true, true, true, true, true, true, true, by decide⟩

theorem r2_conclusion_excluded (vs vm vt vd vh vl vf : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt))) && (!(vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vf; decide +kernel)

theorem r2_probe1_witness : ∃ vs vm vt vd vh vl vp vf : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt))) && (((vs && vf) && (!vp)) && (vm &&
      vt))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r2_probe2_excluded (vs vm vt vd vh vl vf : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt))) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vf; decide +kernel)

-- Round 3. Test the goal (h ∧ l) ∧ p.

theorem r3_premises_witness : ∃ vs vm vt vd vh vl vf : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && vd && ((!vf) || (vm && vt))) = true := by
  exact ⟨true, true, true, true, true, true, true, by decide⟩

theorem r3_conclusion_witness : ∃ vs vm vt vd vh vl vp vf : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt))) && (!((vh && vl) && vp))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r3_original_excluded (vs vm vt vd vh vl vf : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt))) && (!(vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vf; decide +kernel)

theorem r3_probe1_witness : ∃ vs vm vt vd vh vl vp vf : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt))) && (((vs && vf) && (!vp)) && (vm &&
      vt))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

theorem r3_probe2_excluded (vs vm vt vd vh vl vf : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt))) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vf; decide +kernel)

-- Round 4. Set the safeguard premise to ((v ∧ d) ∧ s) → ¬p.

theorem r4_premises_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r4_conclusion_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp))) &&
      (!((vh && vl) && vp))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r4_original_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp))) &&
      (!(vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

theorem r4_probe1_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp))) &&
      (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r4_probe2_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp))) &&
      ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

-- Round 5. Set the override premise to v.

theorem r5_premises_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp)) && vv) = true := by
  exact ⟨true, true, true, true, true, true, false, true, true, by decide⟩

theorem r5_conclusion_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp)) &&
      vv) && (!((vh && vl) && vp))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, true, by decide⟩

theorem r5_original_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp)) &&
      vv) && (!(vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

theorem r5_probe1_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp)) &&
      vv) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, true, by decide⟩

theorem r5_probe2_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp)) &&
      vv) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

-- Round 6. Test the goal h ∧ l.

theorem r6_premises_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp)) && vv) = true := by
  exact ⟨true, true, true, true, true, true, false, true, true, by decide⟩

theorem r6_conclusion_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp)) &&
      vv) && (!(vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

theorem r6_probe1_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp)) &&
      vv) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, true, by decide⟩

theorem r6_probe2_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((!vf) || (vm && vt)) && ((!((vv && vd) && vs)) || (!vp)) &&
      vv) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

-- Round 7. Set the bind premise to (m ∧ t) ↔ (f ∧ (¬v ∨ p)).

theorem r7_premises_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp)) && vv) = true := by
  exact ⟨true, false, false, true, true, false, false, true, true, by decide⟩

theorem r7_conclusion_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp)) && vv) && (!(vh && vl))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, true, by decide⟩

theorem r7_probe1_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp)) && vv) && (((vs && vf) && (!vp)) && (vm && vt))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

theorem r7_probe2_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp)) && vv) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

-- Round 8. Test the goal h ∧ ¬l.

theorem r8_premises_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp)) && vv) = true := by
  exact ⟨true, false, false, true, true, false, false, true, true, by decide⟩

theorem r8_conclusion_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp)) && vv) && (!(vh && (!vl)))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

theorem r8_original_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp)) && vv) && (!(vh && vl))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, true, by decide⟩

theorem r8_probe1_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp)) && vv) && (((vs && vf) && (!vp)) && (vm && vt))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

theorem r8_probe2_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp)) && vv) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

-- Round 9. Remove the override premise.

theorem r9_premises_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r9_conclusion_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && (!(vh && (!vl)))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r9_original_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && (!(vh && vl))) = true := by
  exact ⟨true, false, false, true, true, false, false, true, true, by decide⟩

theorem r9_probe1_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, false, by decide⟩

theorem r9_probe2_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && vd && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

-- Round 10. Set the payment premise to ¬d.

theorem r10_premises_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r10_conclusion_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && (!(vh && (!vl)))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

theorem r10_original_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && (!(vh && vl))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r10_probe1_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r10_probe2_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

-- Round 11. Test the goal (¬h ∧ ¬l).

theorem r11_premises_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vs
      && vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && (!((!vh) && (!vl)))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r11_original_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && (!(vh && vl))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r11_probe1_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r11_probe2_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vs && vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) &&
      vs)) || (!vp))) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

-- Round 12. Remove the initial premise.

theorem r12_premises_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vf
      && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs)) ||
      (!vp))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r12_conclusion_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp))) && (!((!vh) && (!vl)))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r12_original_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp))) && (!(vh && vl))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r12_probe1_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp))) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r12_probe2_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp))) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

-- Round 13. Test the goal ¬(h ∧ l).

theorem r13_premises_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    ((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) && vf
      && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs)) ||
      (!vp))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r13_conclusion_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp))) && (!(!(vh && vl)))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

theorem r13_original_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp))) && (!(vh && vl))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r13_probe1_witness : ∃ vs vm vt vd vh vl vp vf vv : Bool,
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp))) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, false, true, false, false, true, false, by decide⟩

theorem r13_probe2_excluded (vs vm vt vd vh vl vp vf vv : Bool) :
    (((vh == vs) && (vl == ((vs && ((vm && vt) && vd)) || ((!vs) && (vm || vt)))) &&
      vf && (!vd) && ((vm && vt) == (vf && ((!vv) || vp))) && ((!((vv && vd) && vs))
      || (!vp))) && ((!vd) && (vh && vl))) = false := by
  first
  | grind
  | (revert vs vm vt vd vh vl vp vf vv; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vh vl : Bool,
    ((vh && vl)) = true := by
  exact ⟨true, true, by decide⟩

theorem p1_for_p1_possible : ∃ vs vm vt vp vf : Bool,
    ((((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, false, true, by decide⟩

theorem p2_possible : ∃ vd vh vl : Bool,
    ((!((!vd) && (vh && vl)))) = true := by
  exact ⟨false, false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vs vm vt vh vl vp vf : Bool,
    ((vh && vl) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, true, true, false, true, by decide⟩

theorem g_p2_possible : ∃ vd vh vl : Bool,
    ((vh && vl) && (!((!vd) && (vh && vl)))) = true := by
  exact ⟨true, true, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vs vm vt vd vh vl vp vf : Bool,
    ((!((!vd) && (vh && vl))) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, false, false, false, false, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vs vm vt vd vh vl vp vf : Bool,
    ((vh && vl) && (!((!vd) && (vh && vl))) && (((vs && vf) && (!vp)) && (vm && vt))) = true := by
  exact ⟨true, true, true, true, true, true, false, true, by decide⟩

end Philosophy.Tests.Boolean.SleepingBeauty
