module

public import Philosophy.Arguments.Undefinability.Readings
public import Philosophy.Arguments.Undefinability.Comparison

/-!
# Tarski — The undefinability of truth

For intrinsic truth consider complete patterns of partial assignments and compare every common
verdict.
-/

@[expose] public section
namespace Philosophy.Arguments.Undefinability

namespace Revision

open Comparison

def found (e : Step) (c : Clause) :=
  ∃ t, e .eitherWay (Comparison.self e c t) = some true

theorem stages :
    ¬ found kleene .eitherWay ∧ ¬ found kleene .repeatIt := by
  constructor
  · rintro ⟨t,h⟩
    have n : Comparison.self kleene .eitherWay t = none := by
      clear h
      induction t with
      | zero => rfl
      | succ t ih => rw [Comparison.self,ih]; rfl
    rw [n] at h
    contradiction
  · rintro ⟨t,h⟩
    rw [(Comparison.unset _ local_step t).2.2.1] at h
    contradiction

theorem complete :
    found super .eitherWay ∧ found super .repeatIt :=
  ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩

theorem split_codes : (∀ v, ¬ forces start (fun x y => x || y) v) ∧
    forces start (fun x _ => x || !x) true :=
  (Comparison.joint 0).2.2

structure Values where
  own : V
  teller : V
  report : V
  liar : V

def stable (s : Values) :=
  kleene .eitherWay s.own = s.own ∧ kleene .repeatIt s.teller = s.teller ∧
  kleene .eitherWay s.teller = s.report ∧ kleene denial s.liar = s.liar

def compatible (x y : V) := x = none ∨ y = none ∨ x = y
def agrees (s t : Values) :=
  compatible s.own t.own ∧ compatible s.teller t.teller ∧
  compatible s.report t.report ∧ compatible s.liar t.liar
def intrinsic (s : Values) := stable s ∧ ∀ t, stable t → agrees s t

def choose (v : Bool) : Values := ⟨none,some v,some true,none⟩
theorem viable (v : Bool) : stable (choose v) := by
  cases v <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem positive : intrinsic ⟨some true,none,none,none⟩ := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,fun t h => ⟨?_,.inl rfl,.inl rfl,.inl rfl⟩⟩
  have k := h.1
  cases e : t.own with
  | none => exact .inr (.inl rfl)
  | some b =>
    cases b
    · rw [e] at k; contradiction
    · exact .inr (.inr rfl)

theorem withheld (s : Values) (h : intrinsic s) : s.teller = none ∧ s.report = none := by
  have empty : s.teller = none := by
    cases e : s.teller with
    | none => rfl
    | some b =>
      have bad := (h.2 _ (viable (!b))).2.1
      cases b <;> simp [compatible,e,choose] at bad
  exact ⟨empty,h.1.2.2.1.symm.trans (by rw [empty]; rfl)⟩

theorem returned : (¬ ∃ v, fixed denial v) ∧ ∀ s, stable s → s.liar = none := by
  refine ⟨Comparison.total,fun s h => ?_⟩
  have k := h.2.2.2
  cases e : s.liar with
  | none => rfl
  | some b => rw [e] at k; cases b <;> contradiction

theorem shortcut :
    (∃ s, stable s ∧ s.report = some true) ∧
    (∀ s, stable s → s.report ≠ some false) ∧
    ¬ ∃ s, intrinsic s ∧ s.report = some true := by
  refine ⟨⟨choose true,viable _,rfl⟩,?_,?_⟩
  · intro s h
    rw [← h.2.2.1]
    cases s.teller with
    | none => intro bad; contradiction
    | some b => cases b <;> intro bad <;> contradiction
  · rintro ⟨s,h,e⟩
    rw [(withheld _ h).2] at e
    contradiction

theorem detached (s : Values) (h : intrinsic s) :
    kleene .eitherWay s.liar = none ∧ super .eitherWay s.liar = some true := by
  rw [returned.2 s h.1]
  exact ⟨rfl,rfl⟩

end Revision

end Philosophy.Arguments.Undefinability
end
