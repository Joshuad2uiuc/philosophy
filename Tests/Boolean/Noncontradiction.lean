module

import Init

/-!
# Aristotle · Noncontradiction

Does room to suspend judgment preserve practical discrimination?

Two crossings A and B receive independent positive and negative support. A response can be go,
reject, or suspend by doing neither. The common-cue rule compares actions across crossings. No
truth table for negation is stipulated.

## Boolean variables

* `vp` — positive support at A
* `vn` — negative support at A
* `vq` — positive support at B
* `vm` — negative support at B
* `va` — go at A
* `vb` — go at B
* `vx` — reject A
* `vy` — reject B
* `vc` — crossings share a cue

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* exclusive — `(¬(a ∧ x) ∧ ¬(b ∧ y))`
* positive — `((p → a) ∧ (q → b))`
* negative — `((n → x) ∧ (m → y))`
* cue — `(c → ((a ↔ b) ∧ (x ↔ y)))`

Initial goal G — `(¬(p ∧ n) ∧ ¬(q ∧ m))`

* P1 (allow) — `p ∧ n ∧ ¬a ∧ q ∧ ¬m ∧ b ∧ ¬c`
* P2 (forbid) — `c ∧ p ∧ ¬n ∧ ¬q ∧ m ∧ a ∧ ¬b`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Noncontradiction

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!vp) || va) && ((!vq) || vb)) && (((!vn)
      || vx) && ((!vm) || vy)) && ((!vc) || ((va == vb) && (vx == vy)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!vp) || va) && ((!vq) || vb)) && (((!vn)
      || vx) && ((!vm) || vy)) && ((!vc) || ((va == vb) && (vx == vy)))) && (!((!(vp
      && vn)) && (!(vq && vm))))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r0_probe1_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!vp) || va) && ((!vq) || vb)) && (((!vn)
      || vx) && ((!vm) || vy)) && ((!vc) || ((va == vb) && (vx == vy)))) && ((((((vp
      && vn) && (!va)) && vq) && (!vm)) && vb) && (!vc))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r0_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!vp) || va) && ((!vq) || vb)) && (((!vn)
      || vx) && ((!vm) || vy)) && ((!vc) || ((va == vb) && (vx == vy)))) && ((((((vc
      && vp) && (!vn)) && (!vq)) && vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 1. Set the positive premise to (((p ∧ ¬n) → a) ∧ ((q ∧ ¬m) → b)).

theorem r1_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!vn) || vx) && ((!vm) || vy)) && ((!vc) || ((va == vb) &&
      (vx == vy)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!vn) || vx) && ((!vm) || vy)) && ((!vc) || ((va == vb) &&
      (vx == vy)))) && (!((!(vp && vn)) && (!(vq && vm))))) = true := by
  exact ⟨true, true, false, false, false, false, true, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!vn) || vx) && ((!vm) || vy)) && ((!vc) || ((va == vb) &&
      (vx == vy)))) && ((((((vp && vn) && (!va)) && vq) && (!vm)) && vb) && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, true, false, false, by decide⟩

theorem r1_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!vn) || vx) && ((!vm) || vy)) && ((!vc) || ((va == vb) &&
      (vx == vy)))) && ((((((vc && vp) && (!vn)) && (!vq)) && vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 2. Set the negative premise to (((n ∧ ¬p) → x) ∧ ((m ∧ ¬q) → y)).

theorem r2_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy)))) && (!((!(vp && vn)) && (!(vq && vm))))) = true := by
  exact ⟨true, true, false, false, false, false, false, false, false, by decide⟩

theorem r2_probe1_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy)))) && ((((((vp && vn) && (!va)) && vq) &&
      (!vm)) && vb) && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, false, by decide⟩

theorem r2_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy)))) && ((((((vc && vp) && (!vn)) && (!vq)) &&
      vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 3. Set the dispute premise to (((p ∧ n) → (¬a ∧ ¬x)) ∧ ((q ∧ m) → (¬b ∧ ¬y))).

theorem r3_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy))))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy))))) && (!((!(vp && vn)) && (!(vq && vm))))) = true := by
  exact ⟨true, true, false, false, false, false, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy))))) && ((((((vp && vn) && (!va)) && vq) &&
      (!vm)) && vb) && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, false, by decide⟩

theorem r3_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy))))) && ((((((vc && vp) && (!vn)) && (!vq)) &&
      vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 4. Set the contrast premise to (a ∧ ¬b).

theorem r4_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb))) = true := by
  exact ⟨false, false, false, false, true, false, false, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb))) && (!((!(vp && vn)) &&
      (!(vq && vm))))) = true := by
  exact ⟨false, false, true, true, true, false, false, false, false, by decide⟩

theorem r4_probe1_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb))) && ((((((vp && vn) &&
      (!va)) && vq) && (!vm)) && vb) && (!vc))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r4_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb))) && ((((((vc && vp) &&
      (!vn)) && (!vq)) && vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 5. Test the goal (¬b → y).

theorem r5_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb))) = true := by
  exact ⟨false, false, false, false, true, false, false, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb))) && (!((!(!vb)) || vy))) = true := by
  exact ⟨false, false, false, false, true, false, false, false, false, by decide⟩

theorem r5_original_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb))) && (!((!(vp && vn)) &&
      (!(vq && vm))))) = true := by
  exact ⟨false, false, true, true, true, false, false, false, false, by decide⟩

theorem r5_probe1_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb))) && ((((((vp && vn) &&
      (!va)) && vq) && (!vm)) && vb) && (!vc))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r5_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb))) && ((((((vc && vp) &&
      (!vn)) && (!vq)) && vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 6. Set the answered premise to (q ∨ m).

theorem r6_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb)) && (vq || vm)) = true := by
  exact ⟨false, false, true, true, true, false, false, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb)) && (vq || vm)) &&
      (!((!(!vb)) || vy))) = true := by
  exact ⟨false, false, true, true, true, false, false, false, false, by decide⟩

theorem r6_original_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb)) && (vq || vm)) && (!((!(vp
      && vn)) && (!(vq && vm))))) = true := by
  exact ⟨false, false, true, true, true, false, false, false, false, by decide⟩

theorem r6_probe1_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb)) && (vq || vm)) && ((((((vp
      && vn) && (!va)) && vq) && (!vm)) && vb) && (!vc))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r6_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb)) && (vq || vm)) && ((((((vc
      && vp) && (!vn)) && (!vq)) && vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 7. Test the goal (¬y → (q ∧ m)).

theorem r7_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb)) && (vq || vm)) = true := by
  exact ⟨false, false, true, true, true, false, false, false, false, by decide⟩

theorem r7_conclusion_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb)) && (vq || vm)) &&
      (!((!(!vy)) || (vq && vm)))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r7_original_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb)) && (vq || vm)) && (!((!(vp
      && vn)) && (!(vq && vm))))) = true := by
  exact ⟨false, false, true, true, true, false, false, false, false, by decide⟩

theorem r7_probe1_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb)) && (vq || vm)) && ((((((vp
      && vn) && (!va)) && vq) && (!vm)) && vb) && (!vc))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r7_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (va && (!vb)) && (vq || vm)) && ((((((vc
      && vp) && (!vn)) && (!vq)) && vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 8. Remove the contrast premise.

theorem r8_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (vq || vm)) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (vq || vm)) && (!((!(!vy)) || (vq &&
      vm)))) = true := by
  exact ⟨false, false, true, false, false, true, false, false, false, by decide⟩

theorem r8_original_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (vq || vm)) && (!((!(vp && vn)) && (!(vq
      && vm))))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r8_probe1_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (vq || vm)) && ((((((vp && vn) && (!va))
      && vq) && (!vm)) && vb) && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, false, by decide⟩

theorem r8_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (vq || vm)) && ((((((vc && vp) && (!vn))
      && (!vq)) && vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 9. Test the goal (c → ¬((p ∧ ¬n) ∧ (m ∧ ¬q))).

theorem r9_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (vq || vm)) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (vq || vm)) && (!((!vc) || (!((vp &&
      (!vn)) && (vm && (!vq))))))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r9_original_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (vq || vm)) && (!((!(vp && vn)) && (!(vq
      && vm))))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (vq || vm)) && ((((((vp && vn) && (!va))
      && vq) && (!vm)) && vb) && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, false, by decide⟩

theorem r9_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || ((va == vb) && (vx == vy))) && (((!(vp && vn)) || ((!va) && (!vx))) &&
      ((!(vq && vm)) || ((!vb) && (!vy)))) && (vq || vm)) && ((((((vc && vp) && (!vn))
      && (!vq)) && vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 10. Set the cue premise to (c → (a ↔ b)).

theorem r10_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm))
      || ((!vb) && (!vy)))) && (vq || vm)) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r10_conclusion_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm))
      || ((!vb) && (!vy)))) && (vq || vm)) && (!((!vc) || (!((vp && (!vn)) && (vm &&
      (!vq))))))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r10_original_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm))
      || ((!vb) && (!vy)))) && (vq || vm)) && (!((!(vp && vn)) && (!(vq && vm))))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm))
      || ((!vb) && (!vy)))) && (vq || vm)) && ((((((vp && vn) && (!va)) && vq) &&
      (!vm)) && vb) && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, false, by decide⟩

theorem r10_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm))
      || ((!vb) && (!vy)))) && (vq || vm)) && ((((((vc && vp) && (!vn)) && (!vq)) &&
      vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 11. Test the goal (c → ¬(p ∧ m)).

theorem r11_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm))
      || ((!vb) && (!vy)))) && (vq || vm)) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm))
      || ((!vb) && (!vy)))) && (vq || vm)) && (!((!vc) || (!(vp && vm))))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, true, by decide⟩

theorem r11_original_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm))
      || ((!vb) && (!vy)))) && (vq || vm)) && (!((!(vp && vn)) && (!(vq && vm))))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r11_probe1_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm))
      || ((!vb) && (!vy)))) && (vq || vm)) && ((((((vp && vn) && (!va)) && vq) &&
      (!vm)) && vb) && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, false, by decide⟩

theorem r11_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!(vp && (!vn))) || va) && ((!(vq &&
      (!vm))) || vb)) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) &&
      ((!vc) || (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm))
      || ((!vb) && (!vy)))) && (vq || vm)) && ((((((vc && vp) && (!vn)) && (!vq)) &&
      vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 12. Set the positive premise to ((p → a) ∧ (q → b)).

theorem r12_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && (((!vp) || va) && ((!vq) || vb)) && (((!(vn
      && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) || (va == vb)) &&
      (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb) && (!vy)))) &&
      (vq || vm)) = true := by
  exact ⟨false, false, true, false, false, true, false, false, false, by decide⟩

theorem r12_conclusion_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!vp) || va) && ((!vq) || vb)) && (((!(vn
      && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) || (va == vb)) &&
      (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb) && (!vy)))) &&
      (vq || vm)) && (!((!vc) || (!(vp && vm))))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r12_original_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!vp) || va) && ((!vq) || vb)) && (((!(vn
      && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) || (va == vb)) &&
      (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb) && (!vy)))) &&
      (vq || vm)) && (!((!(vp && vn)) && (!(vq && vm))))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r12_probe1_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!vp) || va) && ((!vq) || vb)) && (((!(vn
      && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) || (va == vb)) &&
      (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb) && (!vy)))) &&
      (vq || vm)) && ((((((vp && vn) && (!va)) && vq) && (!vm)) && vb) && (!vc))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r12_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && (((!vp) || va) && ((!vq) || vb)) && (((!(vn
      && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) || (va == vb)) &&
      (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb) && (!vy)))) &&
      (vq || vm)) && ((((((vc && vp) && (!vn)) && (!vq)) && vm) && va) && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 13. Set the positive premise to ((a ↔ (p ∧ ¬n)) ∧ (b ↔ (q ∧ ¬m))).

theorem r13_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && ((va == (vp && (!vn))) && (vb == (vq &&
      (!vm)))) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) ||
      (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb)
      && (!vy)))) && (vq || vm)) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r13_conclusion_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && ((va == (vp && (!vn))) && (vb == (vq &&
      (!vm)))) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) ||
      (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb)
      && (!vy)))) && (vq || vm)) && (!((!vc) || (!(vp && vm))))) = true := by
  exact ⟨true, true, true, true, false, false, false, false, true, by decide⟩

theorem r13_original_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && ((va == (vp && (!vn))) && (vb == (vq &&
      (!vm)))) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) ||
      (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb)
      && (!vy)))) && (vq || vm)) && (!((!(vp && vn)) && (!(vq && vm))))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r13_probe1_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && ((va == (vp && (!vn))) && (vb == (vq &&
      (!vm)))) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) ||
      (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb)
      && (!vy)))) && (vq || vm)) && ((((((vp && vn) && (!va)) && vq) && (!vm)) && vb)
      && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, false, by decide⟩

theorem r13_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && ((va == (vp && (!vn))) && (vb == (vq &&
      (!vm)))) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) ||
      (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb)
      && (!vy)))) && (vq || vm)) && ((((((vc && vp) && (!vn)) && (!vq)) && vm) && va)
      && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Round 14. Test the goal ((c ∧ (p ∧ ¬n)) → (q ∧ ¬m)).

theorem r14_premises_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    (((!(va && vx)) && (!(vb && vy))) && ((va == (vp && (!vn))) && (vb == (vq &&
      (!vm)))) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) ||
      (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb)
      && (!vy)))) && (vq || vm)) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r14_conclusion_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && ((va == (vp && (!vn))) && (vb == (vq &&
      (!vm)))) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) ||
      (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb)
      && (!vy)))) && (vq || vm)) && (!((!(vc && (vp && (!vn)))) || (vq && (!vm))))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

theorem r14_original_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && ((va == (vp && (!vn))) && (vb == (vq &&
      (!vm)))) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) ||
      (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb)
      && (!vy)))) && (vq || vm)) && (!((!(vp && vn)) && (!(vq && vm))))) = true := by
  exact ⟨false, false, true, true, false, false, false, false, false, by decide⟩

theorem r14_probe1_witness : ∃ vp vn vq vm va vb vx vy vc : Bool,
    ((((!(va && vx)) && (!(vb && vy))) && ((va == (vp && (!vn))) && (vb == (vq &&
      (!vm)))) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) ||
      (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb)
      && (!vy)))) && (vq || vm)) && ((((((vp && vn) && (!va)) && vq) && (!vm)) && vb)
      && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, false, false, false, by decide⟩

theorem r14_probe2_excluded (vp vn vq vm va vb vx vy vc : Bool) :
    ((((!(va && vx)) && (!(vb && vy))) && ((va == (vp && (!vn))) && (vb == (vq &&
      (!vm)))) && (((!(vn && (!vp))) || vx) && ((!(vm && (!vq))) || vy)) && ((!vc) ||
      (va == vb)) && (((!(vp && vn)) || ((!va) && (!vx))) && ((!(vq && vm)) || ((!vb)
      && (!vy)))) && (vq || vm)) && ((((((vc && vp) && (!vn)) && (!vq)) && vm) && va)
      && (!vb))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vx vy vc; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vp vn vq vm : Bool,
    (((!(vp && vn)) && (!(vq && vm)))) = true := by
  exact ⟨false, false, false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vp vn vq vm va vb vc : Bool,
    (((((((vp && vn) && (!va)) && vq) && (!vm)) && vb) && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, false, by decide⟩

theorem p2_possible : ∃ vp vn vq vm va vb vc : Bool,
    ((!((((((vc && vp) && (!vn)) && (!vq)) && vm) && va) && (!vb)))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vp vn vq vm va vb vc : Bool) :
    (((!(vp && vn)) && (!(vq && vm))) && ((((((vp && vn) && (!va)) && vq) && (!vm)) &&
      vb) && (!vc))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vc; decide +kernel)

theorem g_p2_possible : ∃ vp vn vq vm va vb vc : Bool,
    (((!(vp && vn)) && (!(vq && vm))) && (!((((((vc && vp) && (!vn)) && (!vq)) && vm)
      && va) && (!vb)))) = true := by
  exact ⟨false, false, false, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vp vn vq vm va vb vc : Bool,
    ((!((((((vc && vp) && (!vn)) && (!vq)) && vm) && va) && (!vb))) && ((((((vp && vn)
      && (!va)) && vq) && (!vm)) && vb) && (!vc))) = true := by
  exact ⟨true, true, true, false, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vp vn vq vm va vb vc : Bool) :
    (((!(vp && vn)) && (!(vq && vm))) && (!((((((vc && vp) && (!vn)) && (!vq)) && vm)
      && va) && (!vb))) && ((((((vp && vn) && (!va)) && vq) && (!vm)) && vb) &&
      (!vc))) = false := by
  first
  | grind
  | (revert vp vn vq vm va vb vc; decide +kernel)

end Philosophy.Tests.Boolean.Noncontradiction
