module

public import Philosophy.Arguments.Achilles.Reconstruction

/-!
# Zeno — Achilles and the tortoise

When does repeating the pursuit itself block completion in any finite time?
-/

@[expose] public section
namespace Philosophy.Arguments.Achilles

namespace Comparison

open Reconstruction
abbrev Plan := Nat → Rat
def rests (p : Plan) : Nat → Rat
  | 0 => 0
  | n+1 => rests p n + p n
def depart (p : Plan) : Nat → Rat
  | 0 => 0
  | n+1 => 1 + depart p n / 2 + rests p (n+1)
def gap (p : Plan) (n : Nat) := 1 + depart p n / 2 - (depart p n - rests p n)
def physical (p : Plan) := ∀ n, 0 ≤ p n
def bounded (p : Plan) := ∃ L, ∀ n, p n ≤ L
theorem running (p : Plan) (n : Nat) :
    depart p (n+1) - depart p n = gap p n + p n ∧
    gap p (n+1) = (gap p n + p n)/2 := by
  unfold gap
  rw [depart,rests]
  grind
theorem leads (p : Plan) (h : physical p) (n : Nat) :
    0 < gap p n ∧ 0 ≤ depart p n ∧ rests p n ≤ depart p n := by
  induction n with
  | zero => simp [gap,depart,rests]; grind
  | succ n ih =>
    have a := running p n
    have b := h n
    rw [rests]
    grind
theorem budget (p : Plan) (h : physical p) : bounded (depart p) ↔ bounded (rests p) := by
  constructor
  · rintro ⟨L,u⟩
    exact ⟨L,fun n => Rat.le_trans (leads p h n).2.2 (u n)⟩
  rintro ⟨L,u⟩
  refine ⟨2+2*L,fun n => ?_⟩
  induction n with
  | zero =>
    have nonneg : 0 ≤ L := u 0
    rw [depart]; grind
  | succ n ih =>
    have b := u (n+1)
    rw [depart]; grind

def positive (p : Plan) := ∀ n, 0 < p n
def paired (p : Plan) := ∀ n, 1 ≤ p (2*n) + p (2*n+1)
theorem pair_cost (p : Plan) (h : paired p) (n : Nat) : (n : Rat) ≤ rests p (2*n) := by
  induction n with
  | zero => simp [rests] <;> grind
  | succ n ih =>
    have a := h n
    rw [show 2*(n+1)=2*n+1+1 by omega,rests,rests,Rat.natCast_add]
    grind
theorem no_budget (p : Plan) (a : physical p) (b : paired p) : ¬bounded (depart p) := by
  intro h
  obtain ⟨L,u⟩ := (budget p a).mp h
  obtain ⟨n,k⟩ := Race.later L
  exact Rat.not_lt.mpr (Rat.le_trans (pair_cost p b n) (u _)) k
def shrink (n : Nat) : Rat := (1/2)^(n+1)
theorem small (n : Nat) : 0 < shrink n := Rat.pow_pos (a := (1/2 : Rat)) (by grind)
theorem sum (n : Nat) : rests shrink n = 1 - (1/2)^n := by
  induction n with
  | zero => simp [rests] <;> grind
  | succ n ih =>
    rw [rests,ih,shrink,Rat.pow_succ]
    grind

inductive View | surface | clock | halts
open View
def fits (v : View) (marks : Bool) (p : Plan) :=
  physical p ∧ (v = surface → marks = true → positive p)
def obstacle (v : View) (p : Plan) :=
  ¬ bounded (depart p) ∨ (v ≠ clock ∧ ∀ n, ∃ k, n ≤ k ∧ 0 < p k)
def zero : Plan := fun _ => 0
def one : Plan := fun _ => 1

theorem ordinary (v : View) :
    fits v false zero ∧ (∀ n, 0 < gap zero n) ∧ ¬ obstacle v zero := by
  have h : physical zero := fun _ => Rat.le_refl
  have a : ∀ n, rests zero n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [rests,ih,zero]; grind
  refine ⟨⟨h,by simp⟩,fun n => (leads _ h n).1,?_⟩
  rintro (x|⟨_,y⟩)
  · exact x ((budget _ h).mpr ⟨0,fun n => by rw [a n]; grind⟩)
  obtain ⟨k,_,e⟩ := y 0
  exact (Rat.lt_irrefl e)
theorem all_stops (v : View) (p : Plan) (h : positive p) (ne : v ≠ clock) :
    obstacle v p := .inr ⟨ne,fun n => ⟨n,Nat.le_refl _,h n⟩⟩
theorem minimal (v : View) (marks : Bool) :
    fits v marks shrink ∧ positive shrink ∧ bounded (depart shrink) ∧
    (obstacle v shrink ↔ v ≠ clock) := by
  have h : physical shrink := fun n => Rat.le_of_lt (small n)
  have b : bounded (depart shrink) := by
    apply (budget _ h).mpr
    refine ⟨1,fun n => ?_⟩
    have pos : 0 < (1/2 : Rat)^n := Rat.pow_pos (by grind)
    rw [sum]; grind
  exact ⟨⟨h,fun _ _ => small⟩,small,b,⟨fun e => (e.resolve_left (fun k => k b)).1,
    all_stops v shrink small⟩⟩
theorem any_positive (v : View) :
    (∀ p, fits v false p → positive p → obstacle v p) ↔ v ≠ clock :=
  ⟨fun h => (minimal v false).2.2.2.mp (h shrink (minimal v false).1 small),
   fun e p _ h => all_stops v p h e⟩
theorem material (v : View) :
    (∀ p, fits v true p → obstacle v p) ↔ v = surface := by
  constructor
  · intro h
    by_cases e : v = surface
    · exact e
    exact False.elim ((ordinary v).2.2 (h zero ⟨(ordinary v).1.1,fun d => (e d).elim⟩))
  rintro rfl p h
  exact all_stops surface p (h.2 rfl rfl) (by grind)
theorem per_pair (v : View) :
    (fits v false one ∧ positive one ∧ paired one) ∧
    ∀ p, fits v false p → positive p → paired p → obstacle v p := by
  refine ⟨⟨⟨fun _ => ?_,by simp⟩,fun _ => ?_,fun _ => ?_⟩,
    fun p h _ k => .inl (no_budget p h.1 k)⟩ <;> unfold one <;> grind
theorem per_rest (v : View) :
    (∀ n, (1:Rat) ≤ one n) ∧ ∀ p, fits v false p → (∀ n, 1 ≤ p n) → obstacle v p := by
  refine ⟨fun _ => Rat.le_refl,fun p h k => .inl (no_budget p h.1 (fun n => ?_))⟩
  have a := k (2*n)
  have b := k (2*n+1)
  grind

def varying (n : Nat) : Rat := if n%2 = 0 then shrink (n/2) else 1
def half : Race := ⟨1/2,1/2,by grind,by grind,by grind⟩
theorem varying_bound :
    positive varying ∧ paired varying ∧ ∀ e : Rat, 0 < e → ∃ n, varying n < e := by
  refine ⟨?_,?_,?_⟩
  · intro n
    unfold varying
    split
    · apply small
    grind
  · intro n
    unfold varying
    rw [ite_eq_left (show 2*n%2=0 by omega),ite_eq_right (show ¬(2*n+1)%2=0 by omega)]
    have := small (2*n/2)
    grind
  intro e he
  obtain ⟨n,h⟩ := half.converges e he
  have y := (h (n+1) (by omega)).1
  have x := half.exact_tail (n+1)
  have z : half.finish = 1 := by unfold Race.finish half; grind
  rw [z] at x y
  change 1 - half.stage (n+1) = 1 * shrink n at x
  refine ⟨2*n,?_⟩
  rw [varying,ite_eq_left (show 2*n%2=0 by omega),show 2*n/2=n by omega]
  grind

theorem sharp (p : Plan) (h : physical p) (L : Rat) :
    (∀ n, depart p n ≤ 2+2*L) ↔ ∀ n, rests p n ≤ L := by
  constructor
  · intro b n
    by_cases le : rests p n ≤ L
    · exact le
    have pos : 0 < rests p n - L := by grind
    obtain ⟨k,ex⟩ := Race.later ((2+2*L)/(rests p n-L))
    have high := (Rat.div_lt_iff pos).mp ex
    have grows : ∀ j : Nat, rests p n ≤ rests p (n+j) ∧
        j*(rests p n-L) ≤ depart p (n+j) := by
      intro j
      induction j with
      | zero =>
        have := (leads p h n).2.1
        grind
      | succ j ih =>
        have := h (n+j)
        have low := b (n+j)
        rw [← Nat.add_assoc,depart,rests,Rat.natCast_add]
        grind
    have := (grows k).2
    have := b (n+k)
    grind
  intro u n
  induction n with
  | zero =>
    have nonneg : 0 ≤ L := u 0
    rw [depart]; grind
  | succ n ih =>
    have b := u (n+1)
    rw [depart]; grind

end Comparison

end Philosophy.Arguments.Achilles
end
