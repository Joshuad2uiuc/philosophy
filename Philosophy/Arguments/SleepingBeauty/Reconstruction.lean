module

public import Std

/-!
# Elga and Lewis — Sleeping Beauty

Can betting settle whether Sleeping Beauty should give Heads one half or one third on waking?
-/

@[expose] public section
namespace Philosophy.Arguments.SleepingBeauty

namespace Reconstruction

-- Exact comparison of x/(x+y) and p/(p+q), excluding empty conditions.
def SameShare (x y p q : Nat) : Prop :=
  0 < x+y ∧ 0 < p+q ∧ x*(p+q) = p*(x+y)

theorem ratio_iff (x y p q : Nat) :
    SameShare x y p q ↔ 0 < x+y ∧ 0 < p+q ∧ x*q = p*y := by
  simp [SameShare,Nat.mul_add,Nat.mul_comm p x]

theorem empty_conditional (p q : Nat) : ¬ SameShare 0 0 p q := by
  simp [SameShare]

structure Centers where
  hm : Nat
  tm : Nat
  tt : Nat
deriving DecidableEq

def Awake (c : Centers) (p q : Nat) := SameShare c.hm (c.tm+c.tt) p q
def Monday (c : Centers) (p q : Nat) := SameShare c.hm c.tm p q
def TailsIndifference (c : Centers) := SameShare c.tm c.tt 1 1

-- Elga carries the fair Monday chance into the Monday conditional.
theorem elga_iff (c : Centers) :
    TailsIndifference c ∧ Monday c 1 1 ↔
    ∃ k, 0 < k ∧ c = ⟨k,k,k⟩ := by
  rw [TailsIndifference,Monday,ratio_iff,ratio_iff]
  constructor
  · intro h
    refine ⟨c.tm,by omega,?_⟩
    cases c
    simp at *
    omega
  · rintro ⟨k,hk,rfl⟩
    simp
    omega

theorem elga (c : Centers) (sym : TailsIndifference c) (fairMonday : Monday c 1 1) :
    Awake c 1 2 := by
  obtain ⟨k,hk,rfl⟩ := (elga_iff c).mp ⟨sym,fairMonday⟩
  rw [Awake,ratio_iff]
  simp
  omega

-- Lewis preserves the uncentered Sunday distribution on waking.
theorem lewis_iff (c : Centers) :
    TailsIndifference c ∧ Awake c 1 1 ↔
    ∃ k, 0 < k ∧ c = ⟨2*k,k,k⟩ := by
  rw [TailsIndifference,Awake,ratio_iff,ratio_iff]
  constructor
  · intro h
    refine ⟨c.tm,by omega,?_⟩
    cases c
    simp at *
    omega
  · rintro ⟨k,hk,rfl⟩
    simp
    omega

theorem lewis (c : Centers) (sym : TailsIndifference c) (keep : Awake c 1 1) :
    Monday c 2 1 := by
  obtain ⟨k,hk,rfl⟩ := (lewis_iff c).mp ⟨sym,keep⟩
  rw [Monday,ratio_iff]
  simp
  omega

-- Both half answers under ordinary conditioning force Tuesday to have
-- zero mass. This argument does not require Tails indifference.
theorem two_halves_iff (c : Centers) :
    Awake c 1 1 ∧ Monday c 1 1 ↔
    ∃ k, 0 < k ∧ c = ⟨k,k,0⟩ := by
  rw [Awake,Monday,ratio_iff,ratio_iff]
  constructor
  · intro h
    refine ⟨c.tm,by omega,?_⟩
    cases c
    simp at *
    omega
  · rintro ⟨k,hk,rfl⟩
    simp
    omega

theorem minimal_conflict :
    (¬ ∃ c, TailsIndifference c ∧ Monday c 1 1 ∧ Awake c 1 1) ∧
    (∃ c, TailsIndifference c ∧ Monday c 1 1) ∧
    (∃ c, TailsIndifference c ∧ Awake c 1 1) ∧
    (∃ c, Awake c 1 1 ∧ Monday c 1 1) := by
  refine ⟨?_, ⟨⟨1,1,1⟩,(elga_iff _).mpr ⟨1,by decide,rfl⟩⟩,
    ⟨⟨2,1,1⟩,(lewis_iff _).mpr ⟨1,by decide,rfl⟩⟩,
    ⟨⟨1,1,0⟩,(two_halves_iff _).mpr ⟨1,by decide,rfl⟩⟩⟩
  rintro ⟨c,sym,mon,awake⟩
  obtain ⟨k,hk,rfl⟩ := (two_halves_iff c).mp ⟨awake,mon⟩
  simp [TailsIndifference,SameShare] at sym
  omega

-- Prior trial weights p,q. Each Heads trial contains h positions and
-- each Tails trial t. Within each trial all positions weigh x or y.
def Pooled (h t x y : Nat) (p q : Nat) := SameShare (h*x) (t*y) p q

theorem pooled_from_first (h t x y p q : Nat) (hh : 0 < h) (ht : 0 < t)
    (first : SameShare x y p q) : Pooled h t x y (h*p) (t*q) := by
  obtain ⟨hxy,hpq,eq⟩ := (ratio_iff _ _ _ _).mp first
  have pos : ∀ a b : Nat, 0 < a+b → 0 < h*a + t*b := by
    intro a b hab
    by_cases ha : 0 < a
    · have := Nat.mul_pos hh ha
      omega
    · have := Nat.mul_pos ht (show 0 < b by omega)
      omega
  rw [Pooled,ratio_iff]
  refine ⟨pos _ _ hxy,pos _ _ hpq,?_⟩
  calc
    h*x*(t*q) = h*t*(x*q) := by ac_rfl
    _ = h*t*(p*y) := by rw [eq]
    _ = h*p*(t*y) := by ac_rfl

theorem first_from_trial (h t x y p q : Nat) (hh : 0 < h) (ht : 0 < t)
    (keep : Pooled h t x y p q) : SameShare x y (p*t) (q*h) := by
  rw [Pooled,ratio_iff] at keep
  obtain ⟨hxy,hpq,eq⟩ := keep
  rw [ratio_iff]
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    simp [hx,hy] at hxy
  · by_cases hp : 0 < p
    · have := Nat.mul_pos hp ht
      omega
    · have := Nat.mul_pos (show 0 < q by omega) hh
      omega
  · calc
      x*(q*h) = h*x*q := by ac_rfl
      _ = p*(t*y) := eq
      _ = p*t*y := by ac_rfl

-- Preserving each trial's prior mass and choosing a position uniformly
-- within it gives p/h and q/t per position. Multiply through by h*t.
theorem trial_construction (h t p q : Nat) (hh : 0 < h) (ht : 0 < t)
    (prior : 0 < p+q) : Pooled h t (p*t) (q*h) p q := by
  rw [Pooled,ratio_iff]
  refine ⟨?_,prior,by ac_rfl⟩
  have eq : h*(p*t) + t*(q*h) = h*t*(p+q) := by grind
  rw [eq]
  exact Nat.mul_pos (Nat.mul_pos hh ht) prior

theorem weighting_agreement_iff (h t p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (hh : 0 < h) : Pooled h t p q p q ↔ h = t := by
  rw [Pooled,ratio_iff]
  have pos := Nat.mul_pos hp hq
  constructor
  · rintro ⟨_,_,eq⟩
    apply (Nat.mul_left_cancel_iff pos).mp
    calc
      p*q*h = h*p*q := by ac_rfl
      _ = p*(t*q) := eq
      _ = p*q*t := by ac_rfl
  · rintro rfl
    have := Nat.mul_pos hh hp
    exact ⟨by omega,by omega,by ac_rfl⟩

-- With trial-preserving initial weights, learning that only r Heads
-- positions and s Tails positions remain changes the odds unless the
-- same fraction of each branch survives. Assume the notice is possible.
theorem update_preserves_iff (h t r s p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (possible : 0 < r*(p*t) + s*(q*h)) :
    Pooled r s (p*t) (q*h) p q ↔ r*t = s*h := by
  rw [Pooled,ratio_iff]
  have eq₁ : r*(p*t)*q = p*q*(r*t) := by ac_rfl
  have eq₂ : p*(s*(q*h)) = p*q*(s*h) := by ac_rfl
  rw [eq₁,eq₂,Nat.mul_left_cancel_iff (Nat.mul_pos hp hq)]
  exact ⟨fun h => h.2.2, fun e => ⟨possible,by omega,e⟩⟩

-- A pre-trial ticket pays twice the stake on the opposite outcome.
-- At each counted settlement buy two tickets costing c and paying v
-- apiece on the selected outcome. h and t count settlements, not wakes.
def SureLoss (h t c v stake : Nat) : Prop :=
  2*(h*v) < stake + 2*(h*c) ∧ 2*stake < stake + 2*(t*c)

theorem book_iff (h t c v : Nat) (ht : 0 < t) :
    (∃ stake, SureLoss h t c v stake) ↔ h*v < (h+t)*c := by
  rw [Nat.add_mul]
  constructor
  · rintro ⟨stake,pay,other⟩
    omega
  · intro over
    have hc : 0 < c := by
      by_cases z : c = 0
      · simp [z] at over
      · omega
    have pos := Nat.mul_pos ht hc
    refine ⟨2*(t*c)-1,?_⟩
    unfold SureLoss
    omega

def LossOf (loss h t c v stake : Nat) :=
  2*(h*v) + loss = stake + 2*(h*c) ∧ 2*stake + loss = stake + 2*(t*c)

theorem opposite_books :
    -- Heads ticket at every waking, priced as if Heads has probability 1/2.
    (2*5 = 10 ∧ LossOf 5 1 2 5 10 15 ∧ ¬ SureLoss 1 1 5 10 15) ∧
    -- Tails ticket once per trial, priced as if Tails has probability 2/3.
    (3*10 = 2*15 ∧ LossOf 5 1 1 10 15 15 ∧ ¬ SureLoss 2 1 10 15 15) := by
  unfold LossOf SureLoss
  decide

end Reconstruction

end Philosophy.Arguments.SleepingBeauty
end
