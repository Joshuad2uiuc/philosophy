module

import Init

/-!
# Mencius · The child at the well

Does private rescue identify immediate compassion?

One observer recognizes the danger. A row separates initial alarm and a later attempt to help.
Audience enables praise. Duty and compassion can coexist. No claim about the frequency or
universality of these motives.

## Boolean variables

* `vc` — compassion active
* `vd` — duty active
* `vp` — seeks praise
* `vu` — audience present
* `va` — immediate alarm
* `vh` — directed rescue attempted
* `vs` — involuntary startle
* `vr` — distress at violating a rule

The comments omit `v` in formulas. Each round after round 0 changes one premise or the goal.
A conclusion witness satisfies the premises and falsifies the goal. A probe witness realizes
the displayed pattern under the premises. The probe label states whether we want that pattern
to be possible (allow) or impossible (forbid).

## Initial premises

* response — `h ↔ (c ∨ (u ∧ p))`
* alarm — `a ↔ (c ∨ s)`
* observed — `h`

Initial goal G — `c`

* P1 (allow) — `((¬u ∧ h) ∧ (d ∧ ¬c)) ∧ ((a ∧ ¬s) ∧ r)`
* P2 (forbid) — `((¬u ∧ h) ∧ (¬c ∧ ¬d)) ∧ s`
-/

set_option maxHeartbeats 2000000

namespace Philosophy.Tests.Boolean.ChildAtTheWell

-- Round 0. Initial premises and goal.

theorem r0_premises_witness : ∃ vc vp vu va vh vs : Bool,
    ((vh == (vc || (vu && vp))) && (va == (vc || vs)) && vh) = true := by
  exact ⟨false, true, true, false, true, false, by decide⟩

theorem r0_conclusion_witness : ∃ vc vp vu va vh vs : Bool,
    (((vh == (vc || (vu && vp))) && (va == (vc || vs)) && vh) && (!vc)) = true := by
  exact ⟨false, true, true, false, true, false, by decide⟩

theorem r0_probe1_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == (vc || (vu && vp))) && (va == (vc || vs)) && vh) && ((((!vu) && vh) &&
      (vd && (!vc))) && ((va && (!vs)) && vr))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r0_probe2_excluded (vc vd vp vu va vh vs : Bool) :
    (((vh == (vc || (vu && vp))) && (va == (vc || vs)) && vh) && ((((!vu) && vh) &&
      ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs; decide +kernel)

-- Round 1. Set the privacy premise to ¬u.

theorem r1_premises_witness : ∃ vc vp vu va vh vs : Bool,
    ((vh == (vc || (vu && vp))) && (va == (vc || vs)) && vh && (!vu)) = true := by
  exact ⟨true, false, false, true, true, false, by decide⟩

theorem r1_conclusion_excluded (vc vp vu va vh vs : Bool) :
    (((vh == (vc || (vu && vp))) && (va == (vc || vs)) && vh && (!vu)) && (!vc)) = false := by
  first
  | grind
  | (revert vc vp vu va vh vs; decide +kernel)

theorem r1_probe1_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == (vc || (vu && vp))) && (va == (vc || vs)) && vh && (!vu)) && ((((!vu) &&
      vh) && (vd && (!vc))) && ((va && (!vs)) && vr))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r1_probe2_excluded (vc vd vp vu va vh vs : Bool) :
    (((vh == (vc || (vu && vp))) && (va == (vc || vs)) && vh && (!vu)) && ((((!vu) &&
      vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs; decide +kernel)

-- Round 2. Set the response premise to h ↔ ((c ∨ d) ∨ (u ∧ p)).

theorem r2_premises_witness : ∃ vc vd vp vu va vh vs : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu)) = true := by
  exact ⟨false, true, false, false, false, true, false, by decide⟩

theorem r2_conclusion_witness : ∃ vc vd vp vu va vh vs : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu)) &&
      (!vc)) = true := by
  exact ⟨false, true, false, false, false, true, false, by decide⟩

theorem r2_probe1_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu)) &&
      ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs)) && vr))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r2_probe2_excluded (vc vd vp vu va vh vs : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu)) &&
      ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs; decide +kernel)

-- Round 3. Set the affect premise to a.

theorem r3_premises_witness : ∃ vc vd vp vu va vh vs : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu) && va) = true := by
  exact ⟨true, false, false, false, true, true, false, by decide⟩

theorem r3_conclusion_witness : ∃ vc vd vp vu va vh vs : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu) && va)
      && (!vc)) = true := by
  exact ⟨false, true, false, false, true, true, true, by decide⟩

theorem r3_probe1_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu) && va)
      && ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs)) && vr))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r3_probe2_excluded (vc vd vp vu va vh vs : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu) && va)
      && ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs; decide +kernel)

-- Round 4. Set the noise premise to ¬s.

theorem r4_premises_witness : ∃ vc vd vp vu va vh vs : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu) && va &&
      (!vs)) = true := by
  exact ⟨true, false, false, false, true, true, false, by decide⟩

theorem r4_conclusion_excluded (vc vd vp vu va vh vs : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu) && va &&
      (!vs)) && (!vc)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs; decide +kernel)

theorem r4_probe1_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu) && va &&
      (!vs)) && ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs)) && vr))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r4_probe2_excluded (vc vd vp vu va vh vs : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == (vc || vs)) && vh && (!vu) && va &&
      (!vs)) && ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs; decide +kernel)

-- Round 5. Set the alarm premise to a ↔ ((c ∨ s) ∨ (d ∧ r)).

theorem r5_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh &&
      (!vu) && va && (!vs)) = true := by
  exact ⟨true, false, false, false, true, true, false, false, by decide⟩

theorem r5_conclusion_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vu) && va && (!vs)) && (!vc)) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r5_probe1_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vu) && va && (!vs)) && ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs))
      && vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r5_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vu) && va && (!vs)) && ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Round 6. Test the goal c ∨ d.

theorem r6_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh &&
      (!vu) && va && (!vs)) = true := by
  exact ⟨true, false, false, false, true, true, false, false, by decide⟩

theorem r6_conclusion_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vu) && va && (!vs)) && (!(vc || vd))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r6_original_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vu) && va && (!vs)) && (!vc)) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r6_probe1_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vu) && va && (!vs)) && ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs))
      && vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r6_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vu) && va && (!vs)) && ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Round 7. Remove the privacy premise.

theorem r7_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh &&
      va && (!vs)) = true := by
  exact ⟨true, false, false, false, true, true, false, false, by decide⟩

theorem r7_conclusion_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && va && (!vs)) && (!(vc || vd))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r7_original_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && va && (!vs)) && (!vc)) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r7_probe1_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && va && (!vs)) && ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs)) && vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r7_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && va && (!vs)) && ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Round 8. Remove the affect premise.

theorem r8_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh &&
      (!vs)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r8_conclusion_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs)) && (!(vc || vd))) = true := by
  exact ⟨false, false, true, true, false, true, false, false, by decide⟩

theorem r8_original_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs)) && (!vc)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r8_probe1_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs)) && ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs)) && vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r8_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs)) && ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Round 9. Set the privacy premise to ¬u.

theorem r9_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh &&
      (!vs) && (!vu)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r9_conclusion_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu)) && (!(vc || vd))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r9_original_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu)) && (!vc)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r9_probe1_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu)) && ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs)) &&
      vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r9_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu)) && ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Round 10. Test the goal c → a.

theorem r10_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh &&
      (!vs) && (!vu)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r10_conclusion_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu)) && (!((!vc) || va))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r10_original_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu)) && (!vc)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r10_probe1_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu)) && ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs)) &&
      vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r10_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && (va == ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu)) && ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Round 11. Set the alarm premise to a → ((c ∨ s) ∨ (d ∧ r)).

theorem r11_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu)) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r11_conclusion_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu)) && (!((!vc) || va))) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r11_original_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu)) && (!vc)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r11_probe1_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu)) && ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs)) &&
      vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r11_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu)) && ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Round 12. Set the reputation premise to ¬p.

theorem r12_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu) && (!vp)) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r12_conclusion_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp)) && (!((!vc) || va))) = true := by
  exact ⟨true, false, false, false, false, true, false, false, by decide⟩

theorem r12_original_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp)) && (!vc)) = true := by
  exact ⟨false, true, false, false, false, true, false, false, by decide⟩

theorem r12_probe1_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp)) && ((((!vu) && vh) && (vd && (!vc))) && ((va &&
      (!vs)) && vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r12_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp)) && ((((!vu) && vh) && ((!vc) && (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Round 13. Set the affect premise to a.

theorem r13_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu) && (!vp) && va) = true := by
  exact ⟨true, false, false, false, true, true, false, false, by decide⟩

theorem r13_conclusion_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp) && va) && (!((!vc) || va))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r13_original_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp) && va) && (!vc)) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r13_probe1_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp) && va) && ((((!vu) && vh) && (vd && (!vc))) &&
      ((va && (!vs)) && vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r13_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp) && va) && ((((!vu) && vh) && ((!vc) && (!vd))) &&
      vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Round 14. Test the goal c.

theorem r14_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu) && (!vp) && va) = true := by
  exact ⟨true, false, false, false, true, true, false, false, by decide⟩

theorem r14_conclusion_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp) && va) && (!vc)) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r14_probe1_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp) && va) && ((((!vu) && vh) && (vd && (!vc))) &&
      ((va && (!vs)) && vr))) = true := by
  exact ⟨false, true, false, false, true, true, false, true, by decide⟩

theorem r14_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp) && va) && ((((!vu) && vh) && ((!vc) && (!vd))) &&
      vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Round 15. Set the calm premise to ¬r.

theorem r15_premises_witness : ∃ vc vd vp vu va vh vs vr : Bool,
    ((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) && vh
      && (!vs) && (!vu) && (!vp) && va && (!vr)) = true := by
  exact ⟨true, false, false, false, true, true, false, false, by decide⟩

theorem r15_conclusion_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp) && va && (!vr)) && (!vc)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r15_probe1_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp) && va && (!vr)) && ((((!vu) && vh) && (vd &&
      (!vc))) && ((va && (!vs)) && vr))) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

theorem r15_probe2_excluded (vc vd vp vu va vh vs vr : Bool) :
    (((vh == ((vc || vd) || (vu && vp))) && ((!va) || ((vc || vs) || (vd && vr))) &&
      vh && (!vs) && (!vu) && (!vp) && va && (!vr)) && ((((!vu) && vh) && ((!vc) &&
      (!vd))) && vs)) = false := by
  first
  | grind
  | (revert vc vd vp vu va vh vs vr; decide +kernel)

-- Compatibility without the round premises. Each allowed probe gets its own witness.
-- A forbidden probe requires the negation of its pattern. G is the initial goal.

theorem g_possible : ∃ vc : Bool,
    (vc) = true := by
  exact ⟨true, by decide⟩

theorem p1_for_p1_possible : ∃ vc vd vu va vh vs vr : Bool,
    (((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs)) && vr))) = true := by
  exact ⟨false, true, false, true, true, false, true, by decide⟩

theorem p2_possible : ∃ vc vd vu vh vs : Bool,
    ((!((((!vu) && vh) && ((!vc) && (!vd))) && vs))) = true := by
  exact ⟨false, false, false, false, false, by decide⟩

theorem g_p1_for_p1_impossible (vc vd vu va vh vs vr : Bool) :
    (vc && ((((!vu) && vh) && (vd && (!vc))) && ((va && (!vs)) && vr))) = false := by
  first
  | grind
  | (revert vc vd vu va vh vs vr; decide +kernel)

theorem g_p2_possible : ∃ vc vd vu vh vs : Bool,
    (vc && (!((((!vu) && vh) && ((!vc) && (!vd))) && vs))) = true := by
  exact ⟨true, false, false, false, false, by decide⟩

theorem p1_p2_for_p1_possible : ∃ vc vd vu va vh vs vr : Bool,
    ((!((((!vu) && vh) && ((!vc) && (!vd))) && vs)) && ((((!vu) && vh) && (vd &&
      (!vc))) && ((va && (!vs)) && vr))) = true := by
  exact ⟨false, true, false, true, true, false, true, by decide⟩

theorem g_p1_p2_for_p1_impossible (vc vd vu va vh vs vr : Bool) :
    (vc && (!((((!vu) && vh) && ((!vc) && (!vd))) && vs)) && ((((!vu) && vh) && (vd &&
      (!vc))) && ((va && (!vs)) && vr))) = false := by
  first
  | grind
  | (revert vc vd vu va vh vs vr; decide +kernel)

end Philosophy.Tests.Boolean.ChildAtTheWell
