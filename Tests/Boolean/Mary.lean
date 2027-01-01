module

import Init

/-!
# Jackson · Mary’s room

Could a completely described classroom leave a new judgment about others?

The actual option always remains and the target about others is true there. The only rival
options all reverse it. They involve an error about the public lesson, a joint quality swap, or
an others-only swap. The latter two keep the public lesson and the physical dossier fixed.

## Boolean variables

* `vu` — public lesson fixed in advance
* `vl` — error about public lesson left open
* `va` — joint quality swap left open
* `vb` — others-only swap left open
* `vs` — Mary can distinguish joint swap by seeing red
* `vr` — shared response assumed
* `vk` — target settled before release
* `vn` — target settled after experience
* `vd` — genuine physical duplicate reverses target
* `vt` — first-person identification fixed in advance

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* lesson — `u → ¬l`
* comparison — `r → ¬b`
* index — `t → ¬a`
* prior — `k ↔ ¬(l ∨ a ∨ b)`
* update — `n ↔ ¬(l ∨ (a ∧ ¬s) ∨ b)`
* dossier — `u`

Initial goal G — `¬k ∧ n`

* P1 (allow) — `((¬k ∧ n) ∧ ¬d) ∧ u`
* P2 (forbid) — `b ∧ n`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.Mary

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vu vl va vb vs vr vk vn vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu) = true := by
  exact ⟨true, false, true, false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ vu vl va vb vs vr vk vn vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu) && (!((!vk) && vn))) = true := by
  exact ⟨true, false, true, false, false, false, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu) && ((((!vk) && vn)
      && (!vd)) && vu)) = true := by
  exact ⟨true, false, true, false, true, false, false, true, false, false, by decide⟩

theorem r0_probe2_excluded (vu vl va vb vs vr vk vn vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu) && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vt; decide +kernel)

-- Round 1. Set the experience premise to s.

theorem r1_premises_witness : ∃ vu vl va vb vs vr vk vn vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs) = true := by
  exact ⟨true, false, false, true, true, false, false, false, false, by decide⟩

theorem r1_conclusion_witness : ∃ vu vl va vb vs vr vk vn vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs) && (!((!vk) &&
      vn))) = true := by
  exact ⟨true, false, false, true, true, false, false, false, false, by decide⟩

theorem r1_probe1_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs) && ((((!vk) &&
      vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, true, false, true, false, false, true, false, false, by decide⟩

theorem r1_probe2_excluded (vu vl va vb vs vr vk vn vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs) && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vt; decide +kernel)

-- Round 2. Set the alignment premise to r.

theorem r2_premises_witness : ∃ vu vl va vb vs vr vk vn vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ vu vl va vb vs vr vk vn vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr) &&
      (!((!vk) && vn))) = true := by
  exact ⟨true, false, false, false, true, true, true, true, false, by decide⟩

theorem r2_probe1_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr) &&
      ((((!vk) && vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, false, by decide⟩

theorem r2_probe2_excluded (vu vl va vb vs vr vk vn vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr) && (vb
      && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vt; decide +kernel)

-- Round 3. Set the opacity premise to ¬t.

theorem r3_premises_witness : ∃ vu vl va vb vs vr vk vn vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vu vl va vb vs vr vk vn vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt))
      && (!((!vk) && vn))) = true := by
  exact ⟨true, false, false, false, true, true, true, true, false, by decide⟩

theorem r3_probe1_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt))
      && ((((!vk) && vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, false, by decide⟩

theorem r3_probe2_excluded (vu vl va vb vs vr vk vn vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt))
      && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vt; decide +kernel)

-- Round 4. Set the rival premise to a.

theorem r4_premises_witness : ∃ vu vl va vb vs vr vk vn vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, by decide⟩

theorem r4_conclusion_excluded (vu vl va vb vs vr vk vn vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va) && (!((!vk) && vn))) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vt; decide +kernel)

theorem r4_probe1_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va) && ((((!vk) && vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, false, by decide⟩

theorem r4_probe2_excluded (vu vl va vb vs vr vk vn vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va) && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vt; decide +kernel)

-- Round 5. Test the goal (¬k ∧ n) ∧ d.

theorem r5_premises_witness : ∃ vu vl va vb vs vr vk vn vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, by decide⟩

theorem r5_conclusion_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va) && (!(((!vk) && vn) && vd))) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, false, by decide⟩

theorem r5_original_excluded (vu vl va vb vs vr vk vn vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va) && (!((!vk) && vn))) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vt; decide +kernel)

theorem r5_probe1_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va) && ((((!vk) && vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, false, by decide⟩

theorem r5_probe2_excluded (vu vl va vb vs vr vk vn vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va) && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vt; decide +kernel)

-- Round 6. Set the identity premise to ¬d.

theorem r6_premises_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && (!vd)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, false, by decide⟩

theorem r6_conclusion_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && (!vd)) && (!(((!vk) && vn) && vd))) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, false, by decide⟩

theorem r6_original_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && (!vd)) && (!((!vk) && vn))) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r6_probe1_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && (!vd)) && ((((!vk) && vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, false, by decide⟩

theorem r6_probe2_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && (!vd)) && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

-- Round 7. Test the goal (¬k ∧ n) ∧ ¬d.

theorem r7_premises_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && (!vd)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, false, by decide⟩

theorem r7_conclusion_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && (!vd)) && (!(((!vk) && vn) && (!vd)))) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r7_original_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && (!vd)) && (!((!vk) && vn))) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r7_probe1_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && (!vd)) && ((((!vk) && vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, false, false, by decide⟩

theorem r7_probe2_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && (!vd)) && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

-- Round 8. Set the identity premise to (a ∨ b) → d.

theorem r8_premises_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && ((!(va || vb)) || vd)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, true, false, by decide⟩

theorem r8_conclusion_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && ((!(va || vb)) || vd)) && (!(((!vk) && vn) && (!vd)))) = true := by
  exact ⟨true, false, true, false, true, true, false, true, true, false, by decide⟩

theorem r8_original_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && ((!(va || vb)) || vd)) && (!((!vk) && vn))) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r8_probe1_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && ((!(va || vb)) || vd)) && ((((!vk) && vn) && (!vd)) && vu)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r8_probe2_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && ((!(va || vb)) || vd)) && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

-- Round 9. Test the goal (¬k ∧ n) ∧ d.

theorem r9_premises_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && ((!(va || vb)) || vd)) = true := by
  exact ⟨true, false, true, false, true, true, false, true, true, false, by decide⟩

theorem r9_conclusion_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && ((!(va || vb)) || vd)) && (!(((!vk) && vn) && vd))) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r9_original_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && ((!(va || vb)) || vd)) && (!((!vk) && vn))) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r9_probe1_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && ((!(va || vb)) || vd)) && ((((!vk) && vn) && (!vd)) && vu)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r9_probe2_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && vr && (!vt)
      && va && ((!(va || vb)) || vd)) && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

-- Round 10. Remove the alignment premise.

theorem r10_premises_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && (!vt) && va
      && ((!(va || vb)) || vd)) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, false, by decide⟩

theorem r10_conclusion_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && (!vt) && va
      && ((!(va || vb)) || vd)) && (!(((!vk) && vn) && vd))) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, false, by decide⟩

theorem r10_original_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && (!vt) && va
      && ((!(va || vb)) || vd)) && (!((!vk) && vn))) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, false, by decide⟩

theorem r10_probe1_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && (!vt) && va
      && ((!(va || vb)) || vd)) && ((((!vk) && vn) && (!vd)) && vu)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r10_probe2_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && (!vt) && va
      && ((!(va || vb)) || vd)) && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

-- Round 11. Test the goal (¬k ∧ d) ∧ (n ↔ ¬b).

theorem r11_premises_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    (((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && (!vt) && va
      && ((!(va || vb)) || vd)) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, false, by decide⟩

theorem r11_conclusion_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && (!vt) && va
      && ((!(va || vb)) || vd)) && (!(((!vk) && vd) && (vn == (!vb))))) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r11_original_witness : ∃ vu vl va vb vs vr vk vn vd vt : Bool,
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && (!vt) && va
      && ((!(va || vb)) || vd)) && (!((!vk) && vn))) = true := by
  exact ⟨true, false, true, true, true, false, false, false, true, false, by decide⟩

theorem r11_probe1_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && (!vt) && va
      && ((!(va || vb)) || vd)) && ((((!vk) && vn) && (!vd)) && vu)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

theorem r11_probe2_excluded (vu vl va vb vs vr vk vn vd vt : Bool) :
    ((((!vu) || (!vl)) && ((!vr) || (!vb)) && ((!vt) || (!va)) && (vk == (!((vl || va)
      || vb))) && (vn == (!((vl || (va && (!vs))) || vb))) && vu && vs && (!vt) && va
      && ((!(va || vb)) || vd)) && (vb && vn)) = false := by
  first
  | grind
  | (revert vu vl va vb vs vr vk vn vd vt; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vk vn : Bool,
    (((!vk) && vn)) = true := by
  exact ⟨false, true, by decide⟩

theorem p1_for_p1_possible : ∃ vu vk vn vd : Bool,
    (((((!vk) && vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem p2_possible : ∃ vb vn : Bool,
    ((!(vb && vn))) = true := by
  exact ⟨false, false, by decide⟩

theorem g_p1_for_p1_possible : ∃ vu vk vn vd : Bool,
    (((!vk) && vn) && ((((!vk) && vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, true, false, by decide⟩

theorem g_p2_possible : ∃ vb vk vn : Bool,
    (((!vk) && vn) && (!(vb && vn))) = true := by
  exact ⟨false, false, true, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vu vb vk vn vd : Bool,
    ((!(vb && vn)) && ((((!vk) && vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

theorem g_p1_p2_for_p1_possible : ∃ vu vb vk vn vd : Bool,
    (((!vk) && vn) && (!(vb && vn)) && ((((!vk) && vn) && (!vd)) && vu)) = true := by
  exact ⟨true, false, false, true, false, by decide⟩

end Philosophy.Tests.Boolean.Mary
