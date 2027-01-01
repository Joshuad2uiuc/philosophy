module

public import Std

/-!
# Williams — Integrity and negative responsibility

Does saving nineteen prisoners settle what Jim should do, or must he also consider what it
means to kill one himself?
-/

@[expose] public section
namespace Philosophy.Arguments.Integrity

namespace Reconstruction

/-- The captain permits Jim to select one of the prisoners. The second agent's
    decision is what to do if Jim declines. Acceptance releases the others. -/
inductive Decision (P : Type)
  | decline
  | accept (victim : P)

inductive Plan | proceed | relent
  deriving DecidableEq

open Decision Plan
variable {P : Type}

def ByJim (a : Decision P) (p : P) : Prop := a = accept p

def ByPedro (plan : Plan) (a : Decision P) (_ : P) : Prop :=
  a = decline ∧ plan = proceed

def Death (plan : Plan) (a : Decision P) (p : P) : Prop :=
  ByJim a p ∨ ByPedro plan a p

def CanSpare (plan : Plan) (group : P → Prop) : Prop :=
  ∃ a, ∀ p, group p → ¬ Death plan a p

/-- Jim can prevent Pedro's killing everyone, yet cannot make Pedro act
    by declining. The first claim fixes a plan, the second varies it. -/
theorem authorship (v p : P) :
    ByPedro proceed decline p ∧ ¬ ByPedro proceed (accept v) p ∧
    ¬ ByJim decline p ∧ ¬ (∀ plan, ByPedro plan decline p) := by
  refine ⟨⟨rfl, rfl⟩, fun h => ?_, ?_, ?_⟩
  · cases h.1
  · intro h; cases h
  · intro h; cases (h relent).2

theorem survivor (plan : Plan) (v p : P) :
    Death plan (accept v) p ↔ v = p := by
  simp [Death, ByJim, ByPedro]

/-- Preventing each death separately need not make their joint prevention possible. -/
theorem can_spare_iff [Nonempty P] (group : P → Prop) :
    CanSpare proceed group ↔ ∃ v, ¬ group v := by
  constructor
  · rintro ⟨a, saves⟩
    cases a with
    | decline =>
      obtain ⟨p⟩ := ‹Nonempty P›
      exact ⟨p, fun h => saves p h (.inr ⟨rfl, rfl⟩)⟩
    | accept v => exact ⟨v, fun h => saves v h (.inl rfl)⟩
  · rintro ⟨v, outside⟩
    refine ⟨accept v, ?_⟩
    intro p inside died
    exact outside (((survivor _ _ _).mp died).symm ▸ inside)

theorem different_counts [Nonempty P] (x y : P) (diff : x ≠ y) :
    (∀ p : P, CanSpare proceed (fun q => q = p)) ∧
    ¬ CanSpare proceed (fun _ : P => True) ∧
    CanSpare relent (fun _ : P => True) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rw [can_spare_iff]
    by_cases h : x = p
    · exact ⟨y, fun g => diff (h.trans g.symm)⟩
    · exact ⟨x, h⟩
  · rw [can_spare_iff]; simp
  · exact ⟨decline, fun p _ => by simp [Death, ByJim, ByPedro]⟩

/-- Outcome scoring has no multiplier based on the identity of the killer.
    "extra" records any additional disutility if Jim acts, possibly victim-specific. -/
def loss {n : Nat} (plan : Plan) (extra : Fin n → Nat) : Decision (Fin n) → Nat
  | decline => if plan = proceed then n else 0
  | accept v => 1 + extra v

def casualties {n : Nat} (plan : Plan) : Decision (Fin n) → List (Fin n)
  | decline => if plan = proceed then List.finRange n else []
  | accept v => [v]

theorem victims {n : Nat} (plan : Plan) (a : Decision (Fin n)) (p : Fin n) :
    p ∈ casualties plan a ↔ Death plan a p := by
  cases a <;> cases plan <;> simp [casualties, Death, ByJim, ByPedro, eq_comm]

theorem counted {n : Nat} (plan : Plan) (a : Decision (Fin n)) :
    (casualties plan a).Nodup ∧ (casualties plan a).length = loss plan (fun _ => 0) a := by
  cases a <;> cases plan <;> simp [casualties, loss, List.nodup_finRange]

def Optimal {n : Nat} (plan : Plan) (extra : Fin n → Nat) (a : Decision (Fin n)) : Prop :=
  ∀ b, loss plan extra a ≤ loss plan extra b

theorem refusal_iff {n : Nat} (extra : Fin n → Nat) :
    Optimal proceed extra decline ↔ ∀ v, n ≤ 1 + extra v := by
  constructor
  · intro h v
    exact h (accept v)
  · intro h b
    cases b with
    | decline => exact Nat.le_refl _
    | accept v => exact h v

theorem ranking_iff {n : Nat} (extra : Fin n → Nat) (v : Fin n) :
    Optimal proceed extra (accept v) ↔
    1 + extra v ≤ n ∧ ∀ u, extra v ≤ extra u := by
  constructor
  · intro h
    refine ⟨h decline, ?_⟩
    intro u
    exact Nat.le_of_add_le_add_left (h (accept u))
  · rintro ⟨h, all⟩ b
    cases b with
    | decline => exact h
    | accept u => exact Nat.add_le_add_left (all u) _

theorem plan_matters {n : Nat} (extra : Fin n → Nat) (a : Decision (Fin n)) :
    Optimal relent extra a ↔ a = decline := by
  cases a with
  | decline => exact ⟨fun _ => rfl, fun _ _ => Nat.zero_le _⟩
  | accept v =>
    constructor
    · intro h
      have g := h decline
      simp [loss] at g
    · intro h; cases h

theorem bounded_penalty {n bound : Nat} (extra : Fin n → Nat)
    (bounded : ∀ v, extra v ≤ bound) (threat : 1 + bound < n) :
    ¬ Optimal proceed extra decline := by
  intro permitted
  let v : Fin n := ⟨0, by omega⟩
  have := (refusal_iff extra).mp permitted v
  have := bounded v
  omega

theorem jim :
    (∀ v : Fin 20, Optimal proceed (fun _ => 0) (accept v)) ∧
    ¬ Optimal proceed (fun _ : Fin 20 => 0) decline ∧
    (∀ cost : Nat, Optimal proceed (fun _ : Fin 20 => cost) decline ↔ 19 ≤ cost) := by
  refine ⟨fun v => (ranking_iff _ v).mpr ⟨by decide, fun _ => Nat.le_refl _⟩,
    bounded_penalty _ (bound := 0) (fun _ => Nat.le_refl _) (by decide), ?_⟩
  intro cost
  rw [refusal_iff]
  constructor
  · intro h; have := h 0; omega
  · intro h v; omega

/-- A deliberately stronger rival gives nonparticipation lexical priority.
    "breach" marks the agent's own violation of a standing commitment. -/
structure Record where
  breach : Bool
  deaths : Nat

def Priority (x y : Record) : Prop :=
  (x.breach = false ∧ y.breach = true) ∨
  (x.breach = y.breach ∧ x.deaths < y.deaths)

def charged (penalty : Nat) (r : Record) := r.deaths + if r.breach then penalty else 0

def Implements (cap : Nat) (score : Record → Nat) : Prop :=
  ∀ x y, x.deaths ≤ cap → y.deaths ≤ cap → (Priority x y ↔ score x < score y)

/-- Matching the rival over a bounded range can hide an underlying disagreement. -/
theorem finite_representation (cap penalty : Nat) :
    Implements cap (charged penalty) ↔ cap < penalty := by
  constructor
  · intro h
    have strict := (h ⟨false,cap⟩ ⟨true,0⟩ (Nat.le_refl _) (Nat.zero_le _)).mp
      (.inl ⟨rfl,rfl⟩)
    simpa [charged] using strict
  · intro h x y a b
    cases x with
    | mk bx dx =>
      cases y with
      | mk byy dy =>
        cases bx <;> cases byy <;> simp [charged, Priority] at * <;> omega

theorem no_natural_score :
    ¬ ∃ score : Record → Nat, ∀ cap, Implements cap score := by
  rintro ⟨score, implements⟩
  have increasing (n : Nat) : n ≤ score ⟨false,n⟩ := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have strict := (implements (n+1) ⟨false,n⟩ ⟨false,n+1⟩ (Nat.le_succ _)
        (Nat.le_refl _)).mp (.inr ⟨rfl, Nat.lt_succ_self _⟩)
      exact Nat.lt_of_le_of_lt ih strict
  let k := score ⟨true,0⟩
  have strict := (implements k ⟨false,k⟩ ⟨true,0⟩ (Nat.le_refl _) (Nat.zero_le _)).mp
    (.inl ⟨rfl,rfl⟩)
  exact Nat.not_lt_of_le (increasing k) strict

theorem counter_ranking :
    Priority ⟨false,20⟩ ⟨true,1⟩ ∧
    charged 0 ⟨true,1⟩ < charged 0 ⟨false,20⟩ ∧
    charged 19 ⟨true,1⟩ = charged 19 ⟨false,20⟩ :=
  ⟨.inl ⟨rfl,rfl⟩, by decide, rfl⟩

end Reconstruction

end Philosophy.Arguments.Integrity
end
