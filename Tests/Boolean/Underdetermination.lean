module

import Init

/-!
# Duhem and Quine · Underdetermination

Does a third signal reading settle a disputed four-probe record?

Controls receive known zero inputs. Four alternating control and signal readings are 0100.
Wiring is fixed across probes unless a final change is specified. Each error flips one bit. An
optional fifth signal reads zero. No statistical independence is assumed.

## Boolean variables

* `vs` — signal present
* `vr` — initial wiring reversed
* `va` — first control error
* `vb` — first signal error
* `vc` — second control error
* `vd` — second signal error
* `ve` — third signal error
* `vf` — last signal wiring reversed

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* controls — `(a ↔ r) ∧ (c ↔ r)`
* signals — `(b ↔ (s ↔ r)) ∧ (d ↔ ¬(s ↔ r))`
* budget — `(¬(a ∧ b) ∧ ¬(c ∧ d)) ∧ ¬((a ∨ b) ∧ (c ∨ d))`

Initial goal G — `¬s`

* P1 (allow) — `(s ∧ ¬r) ∧ ((d ∧ ¬b) ∧ (¬a ∧ ¬c))`
* P2 (allow) — `(¬s ∧ ¬r) ∧ ((b ∧ ¬d) ∧ (¬a ∧ ¬c))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Underdetermination

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd))))) &&
      (!(!vs))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r0_probe1_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd))))) && ((vs &&
      (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r0_probe2_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd))))) && (((!vs)
      && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

-- Round 1. Test the goal ¬r.

theorem r1_premises_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

theorem r1_conclusion_excluded (vs vr va vb vc vd : Bool) :
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd))))) &&
      (!(!vr))) = false := by
  first
  | grind
  | (revert vs vr va vb vc vd; decide +kernel)

theorem r1_original_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd))))) &&
      (!(!vs))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r1_probe1_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd))))) && ((vs &&
      (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r1_probe2_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd))))) && (((!vs)
      && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

-- Round 2. Set the budget premise to ¬((a ∧ b) ∧ (c ∧ d)).

theorem r2_premises_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va && vb) && (vc && vd)))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

theorem r2_conclusion_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va && vb) && (vc && vd)))) && (!(!vr))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r2_original_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va && vb) && (vc && vd)))) && (!(!vs))) = true := by
  exact ⟨true, true, true, true, true, false, by decide⟩

theorem r2_probe1_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va && vb) && (vc && vd)))) && ((vs && (!vr)) && ((vd && (!vb)) && ((!va) &&
      (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r2_probe2_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va && vb) && (vc && vd)))) && (((!vs) && (!vr)) && ((vb && (!vd)) && ((!va)
      && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

-- Round 3. Set the controls premise to a ↔ r.

theorem r3_premises_witness : ∃ vs vr va vb vc vd : Bool,
    ((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va && vb) &&
      (vc && vd)))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va && vb) &&
      (vc && vd)))) && (!(!vr))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r3_original_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va && vb) &&
      (vc && vd)))) && (!(!vs))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r3_probe1_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va && vb) &&
      (vc && vd)))) && ((vs && (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r3_probe2_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va && vb) &&
      (vc && vd)))) && (((!vs) && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

-- Round 4. Set the budget premise to ¬((a ∨ b) ∧ (c ∨ d)).

theorem r4_premises_witness : ∃ vs vr va vb vc vd : Bool,
    ((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va || vb) &&
      (vc || vd)))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

theorem r4_conclusion_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va || vb) &&
      (vc || vd)))) && (!(!vr))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r4_original_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va || vb) &&
      (vc || vd)))) && (!(!vs))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r4_probe1_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va || vb) &&
      (vc || vd)))) && ((vs && (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r4_probe2_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va || vb) &&
      (vc || vd)))) && (((!vs) && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

-- Round 5. Test the goal ¬s ∧ ¬r.

theorem r5_premises_witness : ∃ vs vr va vb vc vd : Bool,
    ((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va || vb) &&
      (vc || vd)))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va || vb) &&
      (vc || vd)))) && (!((!vs) && (!vr)))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r5_original_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va || vb) &&
      (vc || vd)))) && (!(!vs))) = true := by
  exact ⟨true, true, true, true, false, false, by decide⟩

theorem r5_probe1_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va || vb) &&
      (vc || vd)))) && ((vs && (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r5_probe2_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) && (!((va || vb) &&
      (vc || vd)))) && (((!vs) && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

-- Round 6. Set the controls premise to (a ↔ r) ∧ (c ↔ r).

theorem r6_premises_witness : ∃ vs vr va vb vc vd : Bool,
    (((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd)))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd)))) && (!((!vs) && (!vr)))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r6_original_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd)))) && (!(!vs))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r6_probe1_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd)))) && ((vs && (!vr)) && ((vd && (!vb)) && ((!va) &&
      (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem r6_probe2_witness : ∃ vs vr va vb vc vd : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd)))) && (((!vs) && (!vr)) && ((vb && (!vd)) && ((!va)
      && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

-- Round 7. Set the extra premise to e ↔ ¬(s ↔ f).

theorem r7_premises_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    (((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd))) && (ve == (!(vs == vf)))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r7_conclusion_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd))) && (ve == (!(vs == vf)))) && (!((!vs) && (!vr)))) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r7_original_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd))) && (ve == (!(vs == vf)))) && (!(!vs))) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r7_probe1_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd))) && (ve == (!(vs == vf)))) && ((vs && (!vr)) &&
      ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r7_probe2_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd))) && (ve == (!(vs == vf)))) && (((!vs) && (!vr)) &&
      ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

-- Round 8. Set the fixed premise to f ↔ r.

theorem r8_premises_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    (((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd))) && (ve == (!(vs == vf))) && (vf == vr)) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd))) && (ve == (!(vs == vf))) && (vf == vr)) &&
      (!((!vs) && (!vr)))) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r8_original_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd))) && (ve == (!(vs == vf))) && (vf == vr)) &&
      (!(!vs))) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r8_probe1_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd))) && (ve == (!(vs == vf))) && (vf == vr)) && ((vs &&
      (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, true, false, by decide⟩

theorem r8_probe2_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      (!((va || vb) && (vc || vd))) && (ve == (!(vs == vf))) && (vf == vr)) && (((!vs)
      && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

-- Round 9. Set the budget premise to ((¬(a ∧ b) ∧ ¬(c ∧ d)) ∧ ¬((a ∨ b) ∧ (c ∨ d))) ∧ ¬(e ∧
--   ((a ∨ b) ∨ (c ∨ d))).

theorem r9_premises_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    (((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf))) && (vf == vr)) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r9_conclusion_excluded (vs vr va vb vc vd ve vf : Bool) :
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf))) && (vf == vr)) &&
      (!((!vs) && (!vr)))) = false := by
  first
  | grind
  | (revert vs vr va vb vc vd ve vf; decide +kernel)

theorem r9_original_excluded (vs vr va vb vc vd ve vf : Bool) :
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf))) && (vf == vr)) &&
      (!(!vs))) = false := by
  first
  | grind
  | (revert vs vr va vb vc vd ve vf; decide +kernel)

theorem r9_probe1_excluded (vs vr va vb vc vd ve vf : Bool) :
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf))) && (vf == vr)) && ((vs &&
      (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = false := by
  first
  | grind
  | (revert vs vr va vb vc vd ve vf; decide +kernel)

theorem r9_probe2_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf))) && (vf == vr)) && (((!vs)
      && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

-- Round 10. Remove the fixed premise.

theorem r10_premises_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    (((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf)))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r10_conclusion_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf)))) && (!((!vs) && (!vr)))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r10_original_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf)))) && (!(!vs))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r10_probe1_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf)))) && ((vs && (!vr)) &&
      ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r10_probe2_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf)))) && (((!vs) && (!vr)) &&
      ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

-- Round 11. Test the goal (¬s ∧ b) ∧ ¬d.

theorem r11_premises_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    (((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf)))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf)))) && (!(((!vs) && vb) &&
      (!vd)))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r11_original_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf)))) && (!(!vs))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r11_probe1_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf)))) && ((vs && (!vr)) &&
      ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, false, true, by decide⟩

theorem r11_probe2_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf)))) && (((!vs) && (!vr)) &&
      ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

-- Round 12. Set the seal premise to ¬f.

theorem r12_premises_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    (((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf))) && (!vf)) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

theorem r12_conclusion_excluded (vs vr va vb vc vd ve vf : Bool) :
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf))) && (!vf)) && (!(((!vs) &&
      vb) && (!vd)))) = false := by
  first
  | grind
  | (revert vs vr va vb vc vd ve vf; decide +kernel)

theorem r12_original_excluded (vs vr va vb vc vd ve vf : Bool) :
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf))) && (!vf)) && (!(!vs))) = false := by
  first
  | grind
  | (revert vs vr va vb vc vd ve vf; decide +kernel)

theorem r12_probe1_excluded (vs vr va vb vc vd ve vf : Bool) :
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf))) && (!vf)) && ((vs &&
      (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = false := by
  first
  | grind
  | (revert vs vr va vb vc vd ve vf; decide +kernel)

theorem r12_probe2_witness : ∃ vs vr va vb vc vd ve vf : Bool,
    ((((va == vr) && (vc == vr)) && ((vb == (vs == vr)) && (vd == (!(vs == vr)))) &&
      ((((!(va && vb)) && (!(vc && vd))) && (!((va || vb) && (vc || vd)))) && (!(ve &&
      ((va || vb) || (vc || vd))))) && (ve == (!(vs == vf))) && (!vf)) && (((!vs) &&
      (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, false, false, by decide⟩

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vs : Bool,
    ((!vs)) = true := by
  exact ⟨false, by decide⟩

theorem p1_for_p1_possible : ∃ vs vr va vb vc vd : Bool,
    (((vs && (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem p2_for_p2_possible : ∃ vs vr va vb vc vd : Bool,
    ((((!vs) && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vs vr va vb vc vd : Bool) :
    ((!vs) && ((vs && (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = false := by
  first
  | grind
  | (revert vs vr va vb vc vd; decide +kernel)

theorem g_p2_for_p2_possible : ∃ vs vr va vb vc vd : Bool,
    ((!vs) && (((!vs) && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vs vr va vb vc vd : Bool,
    (((vs && (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = true := by
  exact ⟨true, false, false, false, false, true, by decide⟩

theorem p1_p2_for_p2_possible : ∃ vs vr va vb vc vd : Bool,
    ((((!vs) && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vs vr va vb vc vd : Bool) :
    ((!vs) && ((vs && (!vr)) && ((vd && (!vb)) && ((!va) && (!vc))))) = false := by
  first
  | grind
  | (revert vs vr va vb vc vd; decide +kernel)

theorem g_p1_p2_for_p2_possible : ∃ vs vr va vb vc vd : Bool,
    ((!vs) && (((!vs) && (!vr)) && ((vb && (!vd)) && ((!va) && (!vc))))) = true := by
  exact ⟨false, false, false, true, false, false, by decide⟩

end Philosophy.Tests.Boolean.Underdetermination
