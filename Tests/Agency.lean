module

import Philosophy.Agency.Continuations

/-!
# External checks on multiple realization and the two levels of possibility
-/

namespace Tests.Agency

open Philosophy.Agency.Realization
open Philosophy.Agency.Histories
open Philosophy.Agency.List
open Philosophy.Agency.Expression
open Philosophy.Arguments.MultipleRealizability.Reconstruction
open Track

/-- The inherited alarm can be on or off at a later instant in some
deterministic family. The theorem does not specify the machine law. -/
example :
    ∃ (I : Type) (run : I → Path 5 Physical), Deterministic run ∧
      ∃ h s, t3 < s ∧ Alternatives (project Machine.alarm run) t3 h (fun r => r s = true) := by
  obtain ⟨I, run, det, h, s, b, later, ⟨i, ei, yes⟩, j, ej, no⟩ :=
    FixedInput.alternative_alarm t3 ⟨t4, by decide⟩
  refine ⟨I, run, det, h, s, later, ?_⟩
  cases b with
  | true => exact ⟨⟨i, ei, yes⟩, j, ej, no⟩
  | false =>
    refine ⟨⟨j, ej, ?_⟩, i, ei, ?_⟩
    · cases val : project Machine.alarm run j s
      · exact False.elim (no val)
      · exact val
    · exact fun trueAt => Bool.false_ne_true (yes.symm.trans trueAt)

/-- Keep the same alarm and event, now taking only the inherited paths.
No agreement about initial memory or design is required. -/
example (u : Nat → Input) (x : Physical) (s : Time) :
    ¬Alternatives (project Machine.alarm (FixedInput.paths 5 u)) t3 x (fun r => r s = true) :=
  fun both => FixedInput.no_alarm_split u t3 (split_of_alternatives both)

example (u : Nat → Input) (x y : Physical) (k : Nat) :
    Machine.alarm (FixedInput.state u x (k+1)) = Machine.alarm (FixedInput.state u y (k+1)) :=
  (FixedInput.next_alarm u x k).trans (FixedInput.next_alarm u y k).symm

example (u : Nat → Input) :
    CanSplit readRole t3 ∧ ¬Split (project readRole (FixedInput.paths 5 u)) t3 := by
  obtain ⟨may, _, fixed⟩ := FixedInput.role_handoff t3 ⟨t4, by decide⟩ u
  refine ⟨may, ?_⟩
  rintro ⟨h, k, same, diff⟩
  exact diff (fixed _ _ _ same)

example : ¬CanSplit readRole t5 := by
  intro h
  obtain ⟨s, later⟩ := ((can_split_iff _ _).mp h).2.2
  change 4 < s.val at later
  omega

example : ¬CanSplit (id : Bool → Bool) t3 := by
  intro h
  obtain ⟨_, _, ne, e⟩ := ((can_split_iff _ _).mp h).1
  exact ne e

example (e : Endpoint) : past t3 (agential e h1) = past t3 (agential e h2) ∧
    agential e h1 ≠ agential e h2 :=
  ⟨same_past e, fun h => (by decide : h1 ≠ h2) ((distinct_paths ..).mp h)⟩

example : Alternatives (agential none) t3 h1 actionX ∧
    ¬Alternatives (agential none) t3 h1 entersLeft :=
  ⟨(figures none).2.2.1, (coarse_action none).2⟩

example (e : Endpoint) : Pullback (cell e) physical (fun r => (r t1).1 = h1) ∧
    ¬Pullback (Extra.view e) Extra.run Extra.tag ∧
    Alternatives (project (Extra.view e) Extra.run) t3 (some h1) actionX :=
  ⟨six_paths e _, (Extra.preserved_split e).2⟩

open Philosophy.Agency.Continuations

example (e : Endpoint) (k : Track) :
    k ∈ agentialAt e t3 h1 ↔ k = h1 ∨ k = h2 :=
  (mem_agential ..).trans (options e k)

example : physicalAt t3 h1 = [h1] ∧ agentialAt none t3 h1 = [h1, h2] := by decide

example (e : Endpoint) : agentialAt e t3 h4 = [h4, h5, h6] ∧
    agentialAt e t4 h4 = [h4, h5] :=
  ⟨(fourth_track e).1, (fourth_track e).2.1⟩

example (e : Endpoint) : agentialAt e t5 h1 = [h1] := by
  rw [endpoint_irrelevant]
  decide

/-- An identical final observation cannot erase a different past. -/
example : matching [false, true] (fun (b : Bool) (t : Fin 2) => if t = 0 then b else true)
    1 false = [false] := by decide

end Tests.Agency
