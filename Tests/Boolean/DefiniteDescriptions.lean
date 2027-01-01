module

import Init

/-!
# Russell · Definite descriptions

Does agreement about the covered table establish joint identification?

Two tables are visible. Speaker and listener each select one privately. Their answers are total
for their own singleton restrictions. A public pointing cue is a proposed means of coordinating
them.

## Boolean variables

* `va` — left table covered
* `vb` — right table covered
* `vs` — speaker picks left
* `vl` — listener picks left
* `vx` — speaker affirms covered
* `vy` — listener affirms covered
* `vp` — cue indicates left
* `vh` — listener sees cue
* `vq` — listener follows the cue when seen

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* room — `(a ↔ b)`
* speaker — `(x ↔ ((s ∧ a) ∨ (¬s ∧ b)))`
* listener — `(y ↔ ((l ∧ a) ∨ (¬l ∧ b)))`
* answers — `(x ↔ y)`

Initial goal G — `(s ↔ l)`

* P1 (allow) — `((x ∧ y) ∧ ¬(s ↔ l))`
* P2 (forbid) — `((h ∧ q) ∧ ((s ↔ p) ∧ ¬(s ↔ l)))`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.DefiniteDescriptions

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ va vb vs vl vx vy : Bool,
    ((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy)) = true := by
  exact ⟨false, false, false, false, false, false, by decide⟩

theorem r0_conclusion_witness : ∃ va vb vs vl vx vy : Bool,
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy)) && (!(vs == vl))) = true := by
  exact ⟨false, false, true, false, false, false, by decide⟩

theorem r0_probe1_witness : ∃ va vb vs vl vx vy : Bool,
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy)) && ((vx && vy) && (!(vs == vl)))) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

theorem r0_probe2_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy)) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = true := by
  exact ⟨false, false, false, true, false, false, false, true, true, by decide⟩

-- Round 1. Set the room premise to (a ∧ b).

theorem r1_premises_witness : ∃ va vb vs vl vx vy : Bool,
    ((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy)) = true := by
  exact ⟨true, true, false, false, true, true, by decide⟩

theorem r1_conclusion_witness : ∃ va vb vs vl vx vy : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy)) && (!(vs == vl))) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

theorem r1_probe1_witness : ∃ va vb vs vl vx vy : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy)) && ((vx && vy) && (!(vs == vl)))) = true := by
  exact ⟨true, true, true, false, true, true, by decide⟩

theorem r1_probe2_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy)) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, true, by decide⟩

-- Round 2. Set the point premise to (s ↔ p).

theorem r2_premises_witness : ∃ va vb vs vl vx vy vp : Bool,
    ((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp)) = true := by
  exact ⟨true, true, false, false, true, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ va vb vs vl vx vy vp : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp)) && (!(vs == vl))) = true := by
  exact ⟨true, true, false, true, true, true, false, by decide⟩

theorem r2_probe1_witness : ∃ va vb vs vl vx vy vp : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp)) && ((vx && vy) && (!(vs == vl)))) = true := by
  exact ⟨true, true, false, true, true, true, false, by decide⟩

theorem r2_probe2_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp)) && ((vh && vq) && ((vs == vp) &&
      (!(vs == vl))))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, true, by decide⟩

-- Round 3. Set the uptake premise to ((h ∧ q) → (l ↔ p)).

theorem r3_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp))) = true := by
  exact ⟨true, true, false, false, true, true, false, false, false, by decide⟩

theorem r3_conclusion_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp))) &&
      (!(vs == vl))) = true := by
  exact ⟨true, true, false, true, true, true, false, false, false, by decide⟩

theorem r3_probe1_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp))) &&
      ((vx && vy) && (!(vs == vl)))) = true := by
  exact ⟨true, true, false, true, true, true, false, false, false, by decide⟩

theorem r3_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp))) &&
      ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 4. Set the exposure premise to h.

theorem r4_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) = true := by
  exact ⟨true, true, false, false, true, true, false, true, false, by decide⟩

theorem r4_conclusion_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && (!(vs == vl))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, false, by decide⟩

theorem r4_probe1_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vx && vy) && (!(vs == vl)))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, false, by decide⟩

theorem r4_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 5. Set the practice premise to q.

theorem r5_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) = true := by
  exact ⟨true, true, false, false, true, true, false, true, true, by decide⟩

theorem r5_conclusion_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && (!(vs == vl))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r5_probe1_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && ((vx && vy) && (!(vs == vl)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r5_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 6. Test the goal ((s ↔ l) ∧ ¬b).

theorem r6_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) = true := by
  exact ⟨true, true, false, false, true, true, false, true, true, by decide⟩

theorem r6_conclusion_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && (!((vs == vl) && (!vb)))) = true := by
  exact ⟨true, true, false, false, true, true, false, true, true, by decide⟩

theorem r6_original_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && (!(vs == vl))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r6_probe1_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && ((vx && vy) && (!(vs == vl)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r6_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 7. Set the room premise to (a ∧ ¬b).

theorem r7_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) = true := by
  exact ⟨true, false, false, false, false, false, false, true, true, by decide⟩

theorem r7_conclusion_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && (!((vs == vl) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r7_original_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && (!(vs == vl))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r7_probe1_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && ((vx && vy) && (!(vs == vl)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r7_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 8. Set the answers premise to (x ∧ y).

theorem r8_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx && vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) = true := by
  exact ⟨true, false, true, true, true, true, true, true, true, by decide⟩

theorem r8_conclusion_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx && vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && (!((vs == vl) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r8_original_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx && vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && (!(vs == vl))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r8_probe1_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx && vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && ((vx && vy) && (!(vs == vl)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r8_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx && vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 9. Remove the practice premise.

theorem r9_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx && vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) = true := by
  exact ⟨true, false, true, true, true, true, true, true, false, by decide⟩

theorem r9_conclusion_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx && vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && (!((vs == vl) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r9_original_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx && vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && (!(vs == vl))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r9_probe1_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx && vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vx && vy) && (!(vs == vl)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r9_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx && vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 10. Set the answers premise to (x ↔ y).

theorem r10_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) = true := by
  exact ⟨true, false, false, false, false, false, false, true, false, by decide⟩

theorem r10_conclusion_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && (!((vs == vl) && (!vb)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r10_original_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && (!(vs == vl))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r10_probe1_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vx && vy) && (!(vs == vl)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r10_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 11. Test the goal ((s ↔ l) ∧ x).

theorem r11_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) = true := by
  exact ⟨true, false, false, false, false, false, false, true, false, by decide⟩

theorem r11_conclusion_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && (!((vs == vl) && vx))) = true := by
  exact ⟨true, false, false, false, false, false, false, true, false, by decide⟩

theorem r11_original_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && (!(vs == vl))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r11_probe1_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vx && vy) && (!(vs == vl)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r11_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va && (!vb)) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 12. Set the room premise to (a ↔ b).

theorem r12_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) = true := by
  exact ⟨false, false, false, false, false, false, false, true, false, by decide⟩

theorem r12_conclusion_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && (!((vs == vl) && vx))) = true := by
  exact ⟨false, false, false, false, false, false, false, true, false, by decide⟩

theorem r12_original_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && (!(vs == vl))) = true := by
  exact ⟨false, false, false, true, false, false, false, true, false, by decide⟩

theorem r12_probe1_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vx && vy) && (!(vs == vl)))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, false, by decide⟩

theorem r12_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 13. Test the goal (s ↔ l).

theorem r13_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) = true := by
  exact ⟨false, false, false, false, false, false, false, true, false, by decide⟩

theorem r13_conclusion_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && (!(vs == vl))) = true := by
  exact ⟨false, false, false, true, false, false, false, true, false, by decide⟩

theorem r13_probe1_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vx && vy) && (!(vs == vl)))) = true := by
  exact ⟨true, true, false, true, true, true, false, true, false, by decide⟩

theorem r13_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Round 14. Set the practice premise to q.

theorem r14_premises_witness : ∃ va vb vs vl vx vy vp vh vq : Bool,
    ((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) = true := by
  exact ⟨false, false, false, false, false, false, false, true, true, by decide⟩

theorem r14_conclusion_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && (!(vs == vl))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r14_probe1_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && ((vx && vy) && (!(vs == vl)))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

theorem r14_probe2_excluded (va vb vs vl vx vy vp vh vq : Bool) :
    (((va == vb) && (vx == ((vs && va) || ((!vs) && vb))) && (vy == ((vl && va) ||
      ((!vl) && vb))) && (vx == vy) && (vs == vp) && ((!(vh && vq)) || (vl == vp)) &&
      vh && vq) && ((vh && vq) && ((vs == vp) && (!(vs == vl))))) = false := by
  first
  | grind
  | (revert va vb vs vl vx vy vp vh vq; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vs vl : Bool,
    ((vs == vl)) = true := by
  exact ⟨false, false, by decide⟩

theorem p1_for_p1_possible : ∃ vs vl vx vy : Bool,
    (((vx && vy) && (!(vs == vl)))) = true := by
  exact ⟨true, false, true, true, by decide⟩

theorem p2_possible : ∃ vs vl vp vh vq : Bool,
    ((!((vh && vq) && ((vs == vp) && (!(vs == vl)))))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vs vl vx vy : Bool) :
    ((vs == vl) && ((vx && vy) && (!(vs == vl)))) = false := by
  first
  | grind
  | (revert vs vl vx vy; decide +kernel)

theorem g_p2_possible : ∃ vs vl vp vh vq : Bool,
    ((vs == vl) && (!((vh && vq) && ((vs == vp) && (!(vs == vl)))))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vs vl vx vy vp vh vq : Bool,
    ((!((vh && vq) && ((vs == vp) && (!(vs == vl))))) && ((vx && vy) && (!(vs ==
      vl)))) = true := by
  exact ⟨true, false, true, true, false, false, false, by decide⟩

theorem g_p1_p2_for_p1_impossible (vs vl vx vy vp vh vq : Bool) :
    ((vs == vl) && (!((vh && vq) && ((vs == vp) && (!(vs == vl))))) && ((vx && vy) &&
      (!(vs == vl)))) = false := by
  first
  | grind
  | (revert vs vl vx vy vp vh vq; decide +kernel)

end Philosophy.Tests.Boolean.DefiniteDescriptions
