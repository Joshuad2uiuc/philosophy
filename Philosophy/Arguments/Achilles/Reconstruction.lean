module

public import Std

/-!
# Zeno — Achilles and the tortoise

If Achilles reaches the tortoise’s previous position at each checkpoint, must the runners meet
at the limit of those checkpoints?
-/

@[expose] public section
namespace Philosophy.Arguments.Achilles

/- Achilles runs at unit speed. d is a positive lead and q is the speed ratio.
   Times and positions are rational. Convergence is quantified over all
   positive rational tolerances, with no completeness axiom. -/
namespace Reconstruction

def Approaches (s : Nat → Rat) (L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, L - ε < s n ∧ s n < L + ε

def LeftContinuous (f : Rat → Rat) (L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ t, L - δ < t → t < L → f L - ε < f t ∧ f t < f L + ε

def Catchups (A B : Rat → Rat) (s : Nat → Rat) : Prop :=
  ∀ n, A (s (n+1)) = B (s n)

theorem limit_order {s : Nat → Rat} {a b : Rat} (ha : Approaches s a)
    (hb : Approaches s b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  have half : 0 < (a - b)/2 := by grind
  obtain ⟨i,hi⟩ := ha _ half
  obtain ⟨j,hj⟩ := hb _ half
  have l := (hi (i+j) (by omega)).1
  have r := (hj (i+j) (by omega)).2
  grind

theorem sample_left {f : Rat → Rat} {s : Nat → Rat} {L : Rat}
    (approach : Approaches s L) (before : ∀ n, s n < L) (hf : LeftContinuous f L) :
    Approaches (fun n => f (s n)) (f L) := by
  intro ε he
  obtain ⟨δ,hd,h⟩ := hf ε he
  obtain ⟨N,tail⟩ := approach δ hd
  exact ⟨N, fun n hn => h _ (tail n hn).1 (before n)⟩

theorem meeting_at_limit {A B : Rat → Rat} {s : Nat → Rat} {L : Rat}
    (approach : Approaches s L) (before : ∀ n, s n < L) (hits : Catchups A B s)
    (ha : LeftContinuous A L) (hb : LeftContinuous B L) : A L = B L := by
  have a : Approaches (fun n => B (s n)) (A L) := by
    intro ε he
    obtain ⟨δ,hd,h⟩ := ha ε he
    obtain ⟨N,tail⟩ := approach δ hd
    refine ⟨N, fun n hn => ?_⟩
    have u := h _ (tail (n+1) (by omega)).1 (before (n+1))
    rw [hits n] at u
    exact u
  have b := sample_left approach before hb
  exact Rat.le_antisymm (limit_order a b) (limit_order b a)

structure Race where
  d : Rat
  q : Rat
  lead : 0 < d
  moves : 0 < q
  slower : q < 1

namespace Race

def slow (r : Race) (t : Rat) := r.d + r.q * t
def finish (r : Race) := r.d / (1-r.q)
def stage (r : Race) : Nat → Rat
  | 0 => 0
  | n+1 => r.slow (stage r n)

theorem scheduled (r : Race) : Catchups id r.slow r.stage :=
  fun _ => rfl

theorem slack (r : Race) : 0 < 1 - r.q := (Rat.lt_iff_sub_pos _ _).mp r.slower

theorem balance (r : Race) : r.finish * (1-r.q) = r.d :=
  Rat.div_mul_cancel (Rat.ne_of_gt r.slack)

theorem positive (r : Race) : 0 < r.finish := by
  apply (Rat.lt_div_iff r.slack).mpr
  rw [Rat.zero_mul]
  exact r.lead

theorem exact_tail (r : Race) (n : Nat) :
    r.finish - r.stage n = r.finish * r.q ^ n := by
  induction n with
  | zero => rw [stage, Rat.pow_zero, Rat.mul_one]; grind
  | succ n ih =>
    rw [stage, slow, Rat.pow_succ, ← Rat.mul_assoc, ← ih]
    have hh := r.balance
    grind

theorem stage_before_finish (r : Race) (n : Nat) : r.stage n < r.finish := by
  apply (Rat.lt_iff_sub_pos _ _).mpr
  rw [r.exact_tail]
  exact Rat.mul_pos r.positive (Rat.pow_pos r.moves)

theorem increment (r : Race) (t : Rat) :
    r.slow t - t = (1-r.q) * (r.finish - t) := by
  have hh := r.balance
  unfold slow
  grind

theorem before_after (r : Race) (t : Rat) :
    (t < r.slow t ↔ t < r.finish) ∧ (r.slow t < t ↔ r.finish < t) := by
  constructor
  · rw [Rat.lt_iff_sub_pos, r.increment, Rat.mul_pos_iff_of_pos_left r.slack,
        ← Rat.lt_iff_sub_pos]
  · have neg : t - r.slow t = (1-r.q)*(t-r.finish) := by
      have h := r.increment t
      grind
    rw [Rat.lt_iff_sub_pos, neg, Rat.mul_pos_iff_of_pos_left r.slack,
        ← Rat.lt_iff_sub_pos]

theorem leading (r : Race) (n : Nat) :
    r.stage n < r.stage (n+1) ∧ r.stage n < r.slow (r.stage n) := by
  have h := (r.before_after _).1.mpr (r.stage_before_finish n)
  exact ⟨h,h⟩

-- Each of the first n advances is at least (1-q) times the current residual.
theorem tail_bound (r : Race) (n : Nat) :
    n * ((1-r.q)*(r.finish - r.stage n)) ≤ r.stage n := by
  induction n with
  | zero => rw [stage]; grind
  | succ n ih =>
    have hl := (r.leading n).1
    have factor := Rat.mul_le_mul_of_nonneg_left
      (show r.finish - r.stage (n+1) ≤ r.finish - r.stage n by grind) (Rat.le_of_lt r.slack)
    have scaled := Rat.mul_le_mul_of_nonneg_left factor (Rat.natCast_nonneg (a := n))
    have inc : r.stage (n+1) - r.stage n = (1-r.q)*(r.finish - r.stage n) :=
      r.increment _
    rw [Rat.natCast_add]
    grind

theorem later (x : Rat) : ∃ n : Nat, x < n := by
  refine ⟨(x.floor+1).toNat, ?_⟩
  have lo := Rat.lt_floor_add_one x
  have hi := Rat.intCast_le_intCast.mpr (show x.floor+1 ≤ ((x.floor+1).toNat:Int) by omega)
  rw [Rat.intCast_natCast] at hi
  grind

theorem converges (r : Race) : Approaches r.stage r.finish := by
  intro ε he
  have pos := Rat.mul_pos r.slack he
  obtain ⟨N,hN⟩ := later (r.finish / ((1-r.q)*ε))
  refine ⟨N, fun n hn => ?_⟩
  have before := r.stage_before_finish n
  have nn := Rat.natCast_le_natCast.mpr hn
  have big := (Rat.div_lt_iff pos).mp
    (show r.finish / ((1-r.q)*ε) < n by grind)
  constructor
  · by_cases h : r.finish - ε < r.stage n
    · exact h
    have hle := Rat.mul_le_mul_of_nonneg_left
      (show ε ≤ r.finish - r.stage n by grind) (Rat.le_of_lt r.slack)
    have scaled := Rat.mul_le_mul_of_nonneg_left hle (Rat.natCast_nonneg (a := n))
    have bound := r.tail_bound n
    grind
  · grind

theorem continuous (r : Race) : LeftContinuous r.slow r.finish := by
  intro ε he
  refine ⟨ε,he,fun t h k => ?_⟩
  have a := Rat.mul_lt_mul_of_pos_left h r.moves
  have b := Rat.mul_lt_mul_of_pos_left k r.moves
  have c := Rat.mul_lt_mul_of_pos_right r.slower he
  unfold slow
  grind

theorem arrives (r : Race) : r.finish = r.slow r.finish := by
  have ha : LeftContinuous id r.finish := by
    intro ε he
    exact ⟨ε,he, fun t h k => ⟨h,show t < r.finish + ε by grind⟩⟩
  exact meeting_at_limit r.converges r.stage_before_finish r.scheduled ha r.continuous

theorem time_window (r : Race) (runs : Rat → Prop) :
    (∃ t, runs t ∧ t = r.slow t) ↔ runs r.finish := by
  constructor
  · rintro ⟨t,ht,h⟩
    have cmp := r.before_after t
    have eq : t = r.finish := by grind
    exact eq ▸ ht
  · exact fun h => ⟨r.finish,h,r.arrives⟩

-- For any trajectories with the same gap before the limit, continuity
-- of the *gap* at that instant is both sufficient and necessary.
theorem shrinking (r : Race) {t : Rat} (ht : t < r.finish) :
    0 < r.slow t - t ∧ r.slow t - t < r.finish - t := by
  have a := (r.before_after t).1.mpr ht
  have k := r.moves
  have b := Rat.mul_lt_mul_of_pos_right (show 1-r.q < 1 by grind)
    ((Rat.lt_iff_sub_pos _ _).mp ht)
  have e := r.increment t
  grind

theorem endpoint_criterion (r : Race) (A B : Rat → Rat)
    (prior : ∀ t, t < r.finish → B t - A t = r.slow t - t) :
    A r.finish = B r.finish ↔ LeftContinuous (fun t => B t - A t) r.finish := by
  constructor
  · intro meet ε he
    refine ⟨ε,he,fun t ht lt => ?_⟩
    have gap := r.shrinking lt
    dsimp only
    rw [prior t lt,meet]
    grind
  · intro hc
    have zero : Approaches (fun n => B (r.stage n) - A (r.stage n)) 0 := by
      intro ε he
      obtain ⟨N,tail⟩ := r.converges ε he
      refine ⟨N,fun n hn => ?_⟩
      have t := tail n hn
      have gap := r.shrinking (r.stage_before_finish n)
      dsimp only
      rw [prior _ (r.stage_before_finish n)]
      grind
    have h := sample_left r.converges r.stage_before_finish hc
    have e := Rat.le_antisymm (limit_order h zero) (limit_order zero h)
    grind

-- A rival endpoint rule agrees at *every* earlier time, not just the checkpoints.
def jump (r : Race) (t : Rat) := if t < r.finish then r.slow t else t + 1

theorem jumping_race (r : Race) :
    Approaches r.stage r.finish ∧ Catchups id r.jump r.stage ∧
    (∀ t, t < r.finish → r.slow t = r.jump t) ∧ (∀ t, t < r.jump t) ∧
    ¬LeftContinuous r.jump r.finish := by
  have h : Catchups id r.jump r.stage := by
    intro n
    rw [jump, ite_eq_left (r.stage_before_finish n)]
    rfl
  have ahead : ∀ t, t < r.jump t := by
    intro t
    unfold jump
    split
    · exact (r.before_after t).1.mpr ‹_›
    · grind
  refine ⟨r.converges,h,fun t ht => (ite_eq_left ht).symm,ahead,?_⟩
  intro hc
  have ha : LeftContinuous id r.finish := by
    intro ε he
    exact ⟨ε,he, fun t ht k => ⟨ht,show t < r.finish + ε by grind⟩⟩
  have eq : r.finish = r.jump r.finish := meeting_at_limit r.converges r.stage_before_finish h ha hc
  have atEnd := ahead r.finish
  grind

def jumpTogether (r : Race) (t : Rat) := if t < r.finish then t else t + 1

theorem shared_jump (r : Race) :
    r.jumpTogether r.finish = r.jump r.finish ∧
    ¬LeftContinuous r.jumpTogether r.finish ∧ ¬LeftContinuous r.jump r.finish ∧
    LeftContinuous (fun t => r.jump t - r.jumpTogether t) r.finish := by
  have same : r.jumpTogether r.finish = r.jump r.finish := by
    simp [jumpTogether, jump, show ¬r.finish < r.finish from Rat.lt_irrefl]
  have prior : ∀ t, t < r.finish → r.jump t - r.jumpTogether t = r.slow t - t := by
    intro t h
    simp [jumpTogether,jump,h]
  refine ⟨same,?_,r.jumping_race.2.2.2.2,(r.endpoint_criterion _ _ prior).mp same⟩
  intro hc
  have tracks : Catchups r.jumpTogether r.slow r.stage := by
    intro n
    rw [jumpTogether,ite_eq_left (r.stage_before_finish (n+1))]
    rfl
  have eq := meeting_at_limit r.converges r.stage_before_finish tracks hc r.continuous
  have ahead := r.jumping_race.2.2.2.1 r.finish
  have atFinish := r.arrives
  grind

end Race

def decimalRace : Race := ⟨9/10, 1/10, by grind, by grind, by grind⟩

theorem decimal_example :
    decimalRace.stage 1 = 9/10 ∧ decimalRace.stage 2 = 99/100 ∧
    decimalRace.finish = 1 ∧ decimalRace.slow 1 = 1 ∧ decimalRace.slow 2 < 2 := by
  simp only [Race.stage, Race.slow, Race.finish, decimalRace]
  grind

end Reconstruction

end Philosophy.Arguments.Achilles
end
