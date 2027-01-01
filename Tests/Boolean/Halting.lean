module

import Init

/-!
# Turing · Undecidability and the halting problem

Can two forced omissions concern observably different programs?

Each of two programs inverts a definite prediction on its own code. Both return a bit on a
common third input. Rows specify behavior, without a compiler or a proof of realizability in the
register language.

## Boolean variables

* `va` — tester answers on self-query A
* `vb` — tester answers on self-query B
* `vc` — A prediction is halt if answered
* `vd` — B prediction is halt if answered
* `ve` — A halts on itself
* `vf` — B halts on itself
* `vg` — tester explicitly abstains on A
* `vh` — tester explicitly abstains on B
* `vi` — A returns one on control
* `vj` — B returns one on control

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* reply — `((a → (e ↔ ¬c)) ∧ (b → (f ↔ ¬d)))`
* honest — `((a → (c ↔ e)) ∧ (b → (d ↔ f)))`
* modes — `(¬(a ∧ g) ∧ ¬(b ∧ h))`
* waiting — `((¬(a ∨ g) → ¬e) ∧ (¬(b ∨ h) → ¬f))`

Initial goal G — `(¬a ∧ ¬b)`

* P1 (allow) — `((¬a ∧ ¬b) ∧ (¬i ∧ j))`
* P2 (forbid) — `(a ∨ b)`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Halting

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf)))) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r0_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf)))) && (((!va) && (!vb)) && ((!vi)
      && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r0_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf)))) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 1. Test the goal ((¬a ∧ ¬b) ∧ ¬(i ↔ j)).

theorem r1_premises_witness : ∃ va vb vc vd ve vf vg vh : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf)))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf)))) && (!(((!va) && (!vb)) && (!(vi
      == vj))))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, false, by decide⟩

theorem r1_original_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf)))) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

theorem r1_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf)))) && (((!va) && (!vb)) && ((!vi)
      && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r1_probe2_excluded (va vb vc vd ve vf vg vh : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf)))) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh; decide +kernel)

-- Round 2. Set the first premise to ¬i.

theorem r2_premises_witness : ∃ va vb vc vd ve vf vg vh vi : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi)) && (!(((!va) && (!vb))
      && (!(vi == vj))))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, false, by decide⟩

theorem r2_original_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi)) && (!((!va) &&
      (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

theorem r2_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi)) && (((!va) && (!vb))
      && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r2_probe2_excluded (va vb vc vd ve vf vg vh vi : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi)) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi; decide +kernel)

-- Round 3. Set the second premise to j.

theorem r3_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r3_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj) && (!(((!va) &&
      (!vb)) && (!(vi == vj))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r3_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj) && (!((!va) &&
      (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r3_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj) && (((!va) &&
      (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r3_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 4. Test the goal (¬e ∧ ¬f).

theorem r4_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj) && (!((!ve) &&
      (!vf)))) = true := by
  exact ⟨false, false, false, false, true, false, true, false, false, true, by decide⟩

theorem r4_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj) && (!((!va) &&
      (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r4_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj) && (((!va) &&
      (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r4_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 5. Set the explicit premise to ((g → ¬e) ∧ (h → f)).

theorem r5_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r5_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf))) && (!((!ve) && (!vf)))) = true := by
  exact ⟨false, false, false, false, false, true, false, true, false, true, by decide⟩

theorem r5_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf))) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r5_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf))) && (((!va) && (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r5_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf))) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 6. Set the silence premise to ¬g.

theorem r6_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vg)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vg)) && (!((!ve) && (!vf)))) = true := by
  exact ⟨false, false, false, false, false, true, false, true, false, true, by decide⟩

theorem r6_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vg)) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r6_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vg)) && (((!va) && (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r6_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vg)) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 7. Set the silence premise to ¬h.

theorem r7_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r7_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh)) && (!((!ve) && (!vf)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r7_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh)) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r7_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh)) && (((!va) && (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r7_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh)) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 8. Test the goal (¬g ∧ ¬h).

theorem r8_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r8_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh)) && (!((!vg) && (!vh)))) = true := by
  exact ⟨false, false, false, false, false, false, true, false, false, true, by decide⟩

theorem r8_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh)) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r8_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh)) && (((!va) && (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r8_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh)) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 9. Set the protocol premise to (g ↔ h).

theorem r9_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r9_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (!((!vg) && (!vh)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r9_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r9_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (((!va) && (!vb)) && ((!vi)
      && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r9_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 10. Test the goal ((¬a ∧ ¬b) ∧ (¬e ∧ ¬f)).

theorem r10_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r10_conclusion_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (!(((!va) && (!vb)) &&
      ((!ve) && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r10_original_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

theorem r10_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (((!va) && (!vb)) && ((!vi)
      && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r10_probe2_excluded (va vb vc vd ve vf vg vh vi vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!vb) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va ||
      vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && (!vi) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vi vj; decide +kernel)

-- Round 11. Set the honest premise to (a → (c ↔ e)).

theorem r11_premises_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && ((!va) || (vc == ve))
      && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va || vg))) || (!ve)) && ((!(!(vb
      || vh))) || (!vf))) && (!vi) && vj && (((!vg) || (!ve)) && ((!vh) || vf)) &&
      (!vh) && (vg == vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && ((!va) || (vc == ve))
      && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va || vg))) || (!ve)) && ((!(!(vb
      || vh))) || (!vf))) && (!vi) && vj && (((!vg) || (!ve)) && ((!vh) || vf)) &&
      (!vh) && (vg == vh)) && (!(((!va) && (!vb)) && ((!ve) && (!vf))))) = true := by
  exact ⟨false, true, false, true, false, false, false, false, false, true, by decide⟩

theorem r11_original_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && ((!va) || (vc == ve))
      && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va || vg))) || (!ve)) && ((!(!(vb
      || vh))) || (!vf))) && (!vi) && vj && (((!vg) || (!ve)) && ((!vh) || vf)) &&
      (!vh) && (vg == vh)) && (!((!va) && (!vb)))) = true := by
  exact ⟨false, true, false, true, false, false, false, false, false, true, by decide⟩

theorem r11_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && ((!va) || (vc == ve))
      && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va || vg))) || (!ve)) && ((!(!(vb
      || vh))) || (!vf))) && (!vi) && vj && (((!vg) || (!ve)) && ((!vh) || vf)) &&
      (!vh) && (vg == vh)) && (((!va) && (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r11_probe2_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && ((!va) || (vc == ve))
      && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va || vg))) || (!ve)) && ((!(!(vb
      || vh))) || (!vf))) && (!vi) && vj && (((!vg) || (!ve)) && ((!vh) || vf)) &&
      (!vh) && (vg == vh)) && (va || vb)) = true := by
  exact ⟨false, true, false, true, false, false, false, false, false, true, by decide⟩

-- Round 12. Remove the first premise.

theorem r12_premises_witness : ∃ va vb vc vd ve vf vg vh vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && ((!va) || (vc == ve))
      && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va || vg))) || (!ve)) && ((!(!(vb
      || vh))) || (!vf))) && vj && (((!vg) || (!ve)) && ((!vh) || vf)) && (!vh) && (vg
      == vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, true, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vc vd ve vf vg vh vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && ((!va) || (vc == ve))
      && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va || vg))) || (!ve)) && ((!(!(vb
      || vh))) || (!vf))) && vj && (((!vg) || (!ve)) && ((!vh) || vf)) && (!vh) && (vg
      == vh)) && (!(((!va) && (!vb)) && ((!ve) && (!vf))))) = true := by
  exact ⟨false, true, false, true, false, false, false, false, true, by decide⟩

theorem r12_original_witness : ∃ va vb vc vd ve vf vg vh vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && ((!va) || (vc == ve))
      && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va || vg))) || (!ve)) && ((!(!(vb
      || vh))) || (!vf))) && vj && (((!vg) || (!ve)) && ((!vh) || vf)) && (!vh) && (vg
      == vh)) && (!((!va) && (!vb)))) = true := by
  exact ⟨false, true, false, true, false, false, false, false, true, by decide⟩

theorem r12_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && ((!va) || (vc == ve))
      && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va || vg))) || (!ve)) && ((!(!(vb
      || vh))) || (!vf))) && vj && (((!vg) || (!ve)) && ((!vh) || vf)) && (!vh) && (vg
      == vh)) && (((!va) && (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r12_probe2_witness : ∃ va vb vc vd ve vf vg vh vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && ((!va) || (vc == ve))
      && ((!(va && vg)) && (!(vb && vh))) && (((!(!(va || vg))) || (!ve)) && ((!(!(vb
      || vh))) || (!vf))) && vj && (((!vg) || (!ve)) && ((!vh) || vf)) && (!vh) && (vg
      == vh)) && (va || vb)) = true := by
  exact ⟨false, true, false, true, false, false, false, false, true, by decide⟩

-- Round 13. Set the honest premise to ((a → (c ↔ e)) ∧ ((b ∧ j) → (d ↔ f))).

theorem r13_premises_witness : ∃ va vb vc vd ve vf vg vh vj : Bool,
    ((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!(vb && vj)) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) &&
      (((!(!(va || vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) = true := by
  exact ⟨false, false, false, false, false, false, false, false, true, by decide⟩

theorem r13_conclusion_excluded (va vb vc vd ve vf vg vh vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!(vb && vj)) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) &&
      (((!(!(va || vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (!(((!va) && (!vb)) &&
      ((!ve) && (!vf))))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vj; decide +kernel)

theorem r13_original_excluded (va vb vc vd ve vf vg vh vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!(vb && vj)) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) &&
      (((!(!(va || vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (!((!va) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vj; decide +kernel)

theorem r13_probe1_witness : ∃ va vb vc vd ve vf vg vh vi vj : Bool,
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!(vb && vj)) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) &&
      (((!(!(va || vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (((!va) && (!vb)) && ((!vi)
      && vj))) = true := by
  exact ⟨false, false, false, false, false, false, false, false, false, true, by decide⟩

theorem r13_probe2_excluded (va vb vc vd ve vf vg vh vj : Bool) :
    (((((!va) || (ve == (!vc))) && ((!vb) || (vf == (!vd)))) && (((!va) || (vc == ve))
      && ((!(vb && vj)) || (vd == vf))) && ((!(va && vg)) && (!(vb && vh))) &&
      (((!(!(va || vg))) || (!ve)) && ((!(!(vb || vh))) || (!vf))) && vj && (((!vg) ||
      (!ve)) && ((!vh) || vf)) && (!vh) && (vg == vh)) && (va || vb)) = false := by
  first
  | grind
  | (revert va vb vc vd ve vf vg vh vj; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ va vb : Bool,
    (((!va) && (!vb))) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ va vb vi vj : Bool,
    ((((!va) && (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, true, by decide⟩

theorem p2_possible : ∃ va vb : Bool,
    ((!(va || vb))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ va vb vi vj : Bool,
    (((!va) && (!vb)) && (((!va) && (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, true, by decide⟩

theorem g_p2_possible : ∃ va vb : Bool,
    (((!va) && (!vb)) && (!(va || vb))) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ va vb vi vj : Bool,
    ((!(va || vb)) && (((!va) && (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, true, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ va vb vi vj : Bool,
    (((!va) && (!vb)) && (!(va || vb)) && (((!va) && (!vb)) && ((!vi) && vj))) = true := by
  exact ⟨false, false, false, true, by decide⟩

end Philosophy.Tests.Boolean.Halting
