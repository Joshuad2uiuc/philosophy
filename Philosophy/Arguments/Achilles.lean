module

public import Philosophy.Arguments.Achilles.Readings
public import Philosophy.Arguments.Achilles.Comparison

/-!
# Zeno — Achilles and the tortoise

The pause bound is enough only where running times already have a bound. Charge both in the
general case.
-/

@[expose] public section
namespace Philosophy.Arguments.Achilles

namespace Revision
open Comparison

open Reconstruction Comparison.View
structure Journey where
  distance : Plan
  speed : Plan
  time : Plan
  pause : Plan
  clear : physical pause
  moving : positive speed
  duration : positive time
  covers : ∀ n, time n * speed n = distance n

def slower : Journey :=
  ⟨shrink,shrink,one,zero,fun _ => by simp [zero],small,
    fun _ => by unfold one; grind,fun _ => by simp [one]⟩

def rate (n : Nat) : Rat := if n%2 = 0 then 1 else 1/2
def leg (n : Nat) : Rat := if n%2 = 0 then shrink n else 2*shrink n
def vary : Journey := by
  refine ⟨shrink,rate,leg,zero,slower.clear,?_,?_,?_⟩
  · intro n; unfold rate; split <;> grind
  · intro n; have := small n; unfold leg; split <;> grind
  intro n; unfold leg rate; split <;> grind

def old (v : View) (j : Journey) := obstacle v j.pause

theorem inherited : (¬old clock slower ∧ ¬old clock vary) ∧
    (¬old halts slower ∧ ¬old halts vary) :=
  ⟨⟨(ordinary _).2.2,(ordinary _).2.2⟩,⟨(ordinary _).2.2,(ordinary _).2.2⟩⟩

theorem stages (n : Nat) : rests shrink n < 1 ∧
    (slower.distance n = vary.distance n) ∧ 0 < slower.distance n := by
  have a : 0 < (1/2 : Rat)^n := Rat.pow_pos (by grind)
  rw [sum]
  exact ⟨by grind,rfl,small n⟩

def elapsed (j : Journey) (n : Nat) := rests j.time n + rests j.pause n
def obstacleAt (v : View) (j : Journey) :=
  ¬ bounded (elapsed j) ∨ (v ≠ clock ∧ ∀ n, ∃ k, n ≤ k ∧ 0 < j.pause k)

theorem nonneg (p : Plan) (h : physical p) (n : Nat) : 0 ≤ rests p n := by
  induction n with
  | zero => rw [rests]; grind
  | succ n ih => have := h n; rw [rests]; grind

theorem split (j : Journey) : bounded (elapsed j) ↔
    bounded (rests j.time) ∧ bounded (rests j.pause) := by
  constructor
  · rintro ⟨L,u⟩
    refine ⟨⟨L,fun n => ?_⟩,⟨L,fun n => ?_⟩⟩
    · have a := u n
      have := nonneg _ j.clear n
      unfold elapsed at a
      grind
    have a := u n
    have := nonneg _ (fun i => Rat.le_of_lt (j.duration i)) n
    unfold elapsed at a
    grind
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  exact ⟨a+c,fun n => by have := b n; have := d n; unfold elapsed; grind⟩

theorem unlimited : ¬ bounded (rests slower.time) := by
  have h := (budget one (fun _ => by unfold one; grind)).mpr
  exact fun b => no_budget one (fun _ => by unfold one; grind)
    (fun _ => by unfold one; grind) (h b)

theorem rate_bound (p : Plan) (k : Rat) (a : 0 ≤ k)
    (h : ∀ n, p n ≤ k*shrink n) : bounded (rests p) := by
  refine ⟨k,fun n => ?_⟩
  have t : rests p n ≤ k * rests shrink n := by
    induction n with
    | zero => simp [rests]
    | succ n ih =>
      have := h n
      rw [rests,rests,Rat.mul_add]; grind
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (stages n).1) a
  grind

theorem finite_time : bounded (rests vary.time) := by
  refine rate_bound _ 2 (by grind) ?_
  intro n
  change leg n ≤ _
  have := small n
  unfold leg
  split <;> grind

theorem revised : obstacleAt clock slower ∧ ¬ obstacleAt clock vary := by
  have h : bounded (rests zero) := (budget zero (ordinary clock).1.1).mp
    (Classical.byContradiction (fun a => (ordinary clock).2.2 (.inl a)))
  exact ⟨.inl (fun a => unlimited ((split _).mp a).1),
    fun n => n.elim (fun b => b ((split _).mpr ⟨finite_time,h⟩)) (fun k => k.1 rfl)⟩

def original (p : Plan) (h : physical p) : Journey :=
  ⟨gap p,one,gap p,p,h,fun _ => by unfold one; grind,
    fun n => (leads _ h n).1,fun _ => by simp [one]⟩

theorem exact_time (p : Plan) (h : physical p) :
    elapsed (original p h) = depart p := by
  funext n
  change rests (gap p) n + rests p n = _
  induction n with
  | zero => simp [rests,depart]; grind
  | succ n ih =>
    have t := (running p n).1
    rw [rests,rests]; grind

theorem recover (p : Plan) (h : physical p) (v : View) :
    obstacleAt v (original p h) ↔ obstacle v p := by
  unfold obstacleAt
  rw [exact_time]
  exact Iff.rfl

def stepSpeed (n : Nat) : Rat := (1/2)^(n/2)
def stepTime (n : Nat) : Rat :=
  if n%2 = 0 then shrink (n/2) else shrink (n/2) / 2

theorem check_leg (n : Nat) : stepTime n * stepSpeed n = shrink n := by
  unfold stepTime stepSpeed shrink
  have a : (1/2:Rat)^(n/2+1) * (1/2:Rat)^(n/2) = (1/2:Rat)^(n/2+1+n/2) := by
    have aux (i j : Nat) : (1/2:Rat)^i * (1/2:Rat)^j = (1/2:Rat)^(i+j) := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.add_succ i j,Rat.pow_succ _ j,Rat.pow_succ _ (i+j)]; grind
    exact aux _ _
  split
  · rw [a,show n/2+1+n/2=n+1 by omega]
  rw [show n+1=n/2+1+n/2+1 by omega,Rat.pow_succ _ (n/2+1+n/2),← a]
  grind

def steps : Journey := by
  refine ⟨shrink,stepSpeed,stepTime,zero,slower.clear,?_,?_,check_leg⟩
  · intro n
    exact Rat.pow_pos (by grind : (0:Rat) < 1/2)
  intro n
  have := small (n/2)
  unfold stepTime; split <;> grind

theorem pairs (k : Nat) : rests stepTime (2*k) = 3/2 * rests shrink k := by
  induction k with
  | zero => simp [rests]
  | succ k h =>
    rw [show 2*(k+1)=2*k+1+1 by omega,rests,rests,h,rests]
    simp only [stepTime,show 2*k/2=k by omega,show (2*k+1)/2=k by omega,
      ite_eq_left (show 2*k%2=0 by omega),ite_eq_right (show (2*k+1)%2≠0 by omega)]
    grind

theorem floor_free :
    (∀ e : Rat, 0 < e → ∃ n, steps.speed n < e) ∧ bounded (elapsed steps) := by
  constructor
  · intro e he
    obtain ⟨k,h⟩ := half.converges e he
    have t := (h k (by omega)).1
    have f := half.exact_tail k
    change half.finish - half.stage k = half.finish * (1/2)^k at f
    have z : half.finish = 1 := by change (1/2:Rat)/(1-1/2)=1; grind
    refine ⟨2*k,?_⟩
    change (1/2:Rat)^(2*k/2) < e
    rw [show 2*k/2=k by omega]
    grind
  apply (split _).mpr
  refine ⟨⟨3/2,fun n => ?_⟩,(split vary).mp
    (Classical.byContradiction (fun a => revised.2 (.inl a))) |>.2⟩
  change rests stepTime n ≤ _
  let k := n/2
  have h := pairs k
  have t := (stages k).1
  by_cases a : n = 2*k
  · rw [a]; grind
  have b := pairs (k+1)
  have d := (stages (k+1)).1
  have p : 0 < stepTime (n+0) := steps.duration _
  rw [show 2*(k+1)=n+1 by unfold k at *;omega,rests] at b
  grind

def intermittent : Journey := by
  refine ⟨shrink,fun i => if i%2 = 0 then 1 else shrink i,
    fun i => if i%2 = 0 then shrink i else 1,zero,slower.clear,?_,?_,?_⟩
  · intro n; have := small n; dsimp only; split <;> grind
  · intro n; have := small n; dsimp only; split <;> grind
  intro n; split <;> grind

theorem alternate_loss : obstacleAt clock intermittent := by
  refine .inl (fun h => ?_)
  have p : paired intermittent.time := by
    intro n
    change 1 ≤ (if 2*n%2 = 0 then shrink (2*n) else 1) +
      (if (2*n+1)%2 = 0 then shrink (2*n+1) else 1)
    rw [ite_eq_left (show 2*n%2=0 by omega),ite_eq_right (show (2*n+1)%2≠0 by omega)]
    have := small (2*n)
    grind
  have u : physical intermittent.time := fun i => Rat.le_of_lt (intermittent.duration i)
  exact no_budget _ u p ((budget _ u).mpr ((split _).mp h).1)
end Revision

end Philosophy.Arguments.Achilles
end
