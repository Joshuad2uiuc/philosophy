module

public import Philosophy.Arguments.SleepingBeauty.Reconstruction

/-!
# Elga and Lewis — Sleeping Beauty

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.SleepingBeauty

/-!
## Alternative premises

What changes if Beauty can buy only one later ticket?
-/

namespace Alternatives
open Reconstruction

def loss (k h t c v s : Nat) :=
  k*(h*v) < s+k*(h*c) ∧ 2*s < s+k*(t*c)

theorem boundary (k h t c v : Nat) :
    (∃ s, loss k h t c v s) ↔
      0 < k*(t*c) ∧ k*(h*v)+2 ≤ k*((h+t)*c) := by
  rw [Nat.add_mul,Nat.mul_add]
  unfold loss
  constructor
  · rintro ⟨s,l,r⟩
    omega
  · intro h'
    exact ⟨k*(t*c)-1,by omega⟩

theorem recover (h t c v : Nat) (ht : 0 < t) :
    (∃ s, loss 2 h t c v s) ↔ h*v < (h+t)*c :=
  book_iff h t c v ht

theorem minimum (k : Nat) :
    (∃ s, loss k 1 2 1 2 s) ↔ 2 ≤ k := by
  rw [boundary]
  simp
  omega

theorem currency (u : Nat) :
    (∃ s, loss 1 1 2 u (2*u) s) ↔ 2 ≤ u := by
  rw [boundary]
  simp
  omega

theorem contrast :
    (¬ ∃ s, loss 1 1 2 1 2 s) ∧ loss 2 1 2 1 2 3 ∧
    loss 1 1 2 10 20 15 ∧ ¬ loss 1 1 1 10 20 15 :=
  ⟨fun h => absurd ((minimum 1).mp h) (by decide),by unfold loss; decide⟩
end Alternatives

/-!
## Boundary case

Does a half after hearing Monday imply a third on waking?
-/

namespace Boundary
open Reconstruction

/- Equal subslots per center. A truthful Monday announcement reaches
h Heads-Monday subslots and t Tails-Monday subslots. -/
structure Policy where
  slots : Nat
  h : Nat
  t : Nat
  yes : 0 < h
  boundH : h ≤ slots
  boundT : t ≤ slots

def heard (d : Policy) (c : Centers) : Centers :=
  ⟨c.hm*d.h,c.tm*d.t,0⟩

def silent (d : Policy) (c : Centers) : Centers :=
  ⟨c.hm*(d.slots-d.h),c.tm*(d.slots-d.t),c.tt*d.slots⟩

theorem neutral (d : Policy) (c : Centers) (p q : Nat) (same : d.h = d.t) :
    Awake (heard d c) p q ↔ Monday c p q := by
  rw [Awake,Monday,ratio_iff,ratio_iff]
  simp only [heard,Nat.add_zero,← same,← Nat.add_mul]
  have hp := d.yes
  have eq : c.hm*d.h*q = c.hm*q*d.h := by ac_rfl
  rw [eq,← Nat.mul_assoc, Nat.mul_right_cancel_iff hp]
  exact and_congr ⟨fun h => Nat.pos_of_mul_pos_right h,fun h => Nat.mul_pos h hp⟩ Iff.rfl

theorem conflict (d : Policy) (same : d.h = d.t) :
    ¬ ∃ c, TailsIndifference c ∧ Awake (heard d c) 1 1 ∧ Awake c 1 1 := by
  rintro ⟨c,sym,hit,keep⟩
  exact minimal_conflict.1 ⟨c,sym,(neutral d c 1 1 same).mp hit,keep⟩

theorem selective (d : Policy) (c : Centers) (sym : TailsIndifference c)
    (keep : Awake c 1 1) :
    Awake (heard d c) 1 1 ↔ 2*d.h = d.t := by
  obtain ⟨k,hk,rfl⟩ := (lewis_iff _).mp ⟨sym,keep⟩
  rw [Awake,ratio_iff]
  simp only [heard,Nat.add_zero,Nat.mul_one,Nat.one_mul]
  have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) d.yes
  have eq : 2*k*d.h = k*(2*d.h) := by ac_rfl
  rw [eq,Nat.mul_left_cancel_iff hk]
  rw [eq] at pos
  exact ⟨fun h => h.2.2,fun h => ⟨by omega,by omega,h⟩⟩

theorem silence (d : Policy) (c : Centers) (sym : TailsIndifference c)
    (keep : Awake c 1 1) :
    Awake (silent d c) 1 1 ↔ 2*d.h = d.t := by
  obtain ⟨k,hk,rfl⟩ := (lewis_iff _).mp ⟨sym,keep⟩
  rw [Awake,ratio_iff]
  simp only [silent,Nat.mul_one,Nat.one_mul]
  have eq : 2*k*(d.slots-d.h) = k*(2*(d.slots-d.h)) := by ac_rfl
  have p := d.yes
  have a := d.boundH
  have b := d.boundT
  have live := Nat.mul_pos hk (show 0 < d.slots by omega)
  rw [eq,← Nat.mul_add,Nat.mul_left_cancel_iff hk]
  rw [Nat.mul_add]
  omega

theorem delayed (d : Policy) (c : Centers) (sym : TailsIndifference c)
    (keep : Awake c 1 1) (hit : Awake (heard d c) 1 1) :
    (silent d c).tm * 2 < (silent d c).hm := by
  have r := (selective d c sym keep).mp hit
  obtain ⟨k,hk,rfl⟩ := (lewis_iff _).mp ⟨sym,keep⟩
  have p := d.yes
  have a := d.boundT
  simp only [silent]
  rw [Nat.mul_assoc,Nat.mul_comm 2 k,Nat.mul_assoc]
  exact (Nat.mul_lt_mul_left hk).mpr (by omega)

/- Agreeing with the day conditional itself is a sharper target than
merely preserving one half. Both Monday centers have positive mass. -/
theorem same_as_day (d : Policy) (c : Centers) (a : 0 < c.hm) (b : 0 < c.tm) :
    Awake (heard d c) c.hm c.tm ↔ d.h = d.t := by
  rw [Awake,ratio_iff]
  simp only [heard,Nat.add_zero]
  have l : c.hm*d.h*c.tm = c.hm*c.tm*d.h := by ac_rfl
  rw [l,← Nat.mul_assoc,Nat.mul_left_cancel_iff (Nat.mul_pos a b)]
  have pos := Nat.mul_pos a d.yes
  omega

/- Outcome-preserving redistribution for a day-only update when both
outcomes have surviving centers. -/
def transfer (c : Centers) : Centers := ⟨c.hm,c.tm+c.tt,0⟩

theorem reallocate (c : Centers) (p q : Nat) :
    Awake (transfer c) p q ↔ Awake c p q := by
  simp [Awake,transfer]

theorem mechanism (d : Policy) (c : Centers) (sym : TailsIndifference c)
    (keep : Awake c 1 1) :
    (Awake (heard d c) 1 1 ↔ Awake (silent d c) 1 1) ∧
    Awake (transfer c) 1 1 ∧ Monday c 2 1 ∧ ¬ Monday c 1 1 :=
  ⟨(selective d c sym keep).trans (silence d c sym keep).symm,
    (reallocate c 1 1).mpr keep,lewis c sym keep,
    fun h => minimal_conflict.1 ⟨c,sym,h,keep⟩⟩

def half : Centers := ⟨2,1,1⟩
def thirds : Centers := ⟨1,1,1⟩
def selectivePolicy : Policy := ⟨2,1,2,by decide,by decide,by decide⟩
def always : Policy := ⟨2,2,2,by decide,by decide,by decide⟩

theorem concrete :
    heard selectivePolicy half = transfer half ∧
    silent selectivePolicy half = ⟨2,0,2⟩ ∧
    Awake (silent selectivePolicy half) 1 1 ∧
    Monday (silent selectivePolicy half) 1 0 ∧
    Awake (heard always half) 2 1 ∧
    Awake (heard always thirds) 1 1 ∧
    Awake thirds 1 2 := by
  unfold Awake Monday SameShare half thirds always selectivePolicy heard silent transfer
  decide

/- Every integer split of the displaced Tuesday mass, with the two
Monday masses held in place. z units move to the opposite outcome. -/
def shift (c : Centers) (z : Nat) : Centers := ⟨c.hm+z,c.tm+(c.tt-z),0⟩

theorem unique_repair (c : Centers) (z : Nat) (allowed : z ≤ c.tt)
    (keep : Awake c 1 1) : Awake (shift c z) 1 1 ↔ z = 0 := by
  rw [Awake,ratio_iff] at keep ⊢
  simp only [shift,Nat.add_zero,Nat.mul_one,Nat.one_mul] at keep ⊢
  omega

theorem contrary_map :
    Awake (shift half 1) 3 1 ∧ ¬ Awake (shift half 1) 1 1 ∧
    shift half 0 = transfer half := by
  unfold Awake SameShare shift half transfer
  decide

theorem backwards (c : Centers) (sym : TailsIndifference c)
    (d : Policy) (same : d.h = d.t) :
    (Awake (heard d c) 1 1 → Awake c 1 2) ∧
    (Awake (transfer c) 1 1 ↔ Awake c 1 1) :=
  ⟨fun h => elga c sym ((neutral d c 1 1 same).mp h),reallocate _ _ _⟩

/- Both Monday centers survive in the silent branch of this policy.
Imaging here is an extension of the day-only thought experiment. -/
def interior : Policy := ⟨3,1,2,by decide,by decide,by decide⟩

theorem discriminate :
    heard interior half = transfer half ∧
    silent interior half = ⟨4,1,3⟩ ∧
    Awake (silent interior half) 1 1 ∧
    Monday (silent interior half) 4 1 ∧
    Awake (transfer (silent interior half)) 1 1 := by
  unfold Awake Monday SameShare half interior heard silent transfer
  decide
end Boundary

/-!
## Related arguments

If learning Monday raises the probability of Heads, does that show Beauty received news like a
successful prophet’s advice?
-/

namespace Exchange

open Reconstruction

-- One interview on Heads, n equal interviews on Tails.
-- x and y are weights per interview on the two outcomes.
def Rises (x y n : Nat) : Prop := x * (x + n*y) > x * (x+y)
def Multiplier (a b c d n : Nat) : Prop := c*b = n*(a*d)
def SameRise (x y z w n : Nat) : Prop :=
  (x*(x+n*y) - x*(x+y)) * ((z+w)*(z+n*w)) =
  (z*(z+n*w) - z*(z+w)) * ((x+y)*(x+n*y))

theorem day_news (x y n : Nat) (a : 0 < x) (b : 0 < y) (h : 1 < n) :
    Rises x y n ∧ Multiplier x (n*y) x y n := by
  have pos : y < n*y := by simpa using Nat.mul_lt_mul_of_pos_right h b
  exact ⟨Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left pos x) a, by unfold Multiplier; ac_rfl⟩

theorem size_of_rise (x y u : Nat) :
    x*(x+(u+1)*y) - x*(x+y) = x*u*y := by
  have eq : x*(x+(u+1)*y) = x*(x+y) + x*u*y := by grind
  rw [eq]
  omega

theorem common_rise (p q n : Nat) (a : 0 < p) (b : 0 < q) (h : 1 < n) :
    SameRise p q (n*p) q n ↔ p = q := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hu : 0 < u := by omega
  unfold SameRise
  rw [size_of_rise, size_of_rise]
  have pos : 0 < (u+1)*p*u*q*(p+q) := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) a) hu) b) (by omega)
  have lhs : p*u*q*((u.succ*p+q)*(u.succ*p+u.succ*q)) =
      (u+1)*p*u*q*(p+q)*(u.succ*p+q) := by grind
  have rhs : u.succ*p*u*q*((p+q)*(p+u.succ*q)) =
      (u+1)*p*u*q*(p+q)*(p+u.succ*q) := by grind
  rw [lhs,rhs,Nat.mul_left_cancel_iff pos]
  have mul : u.succ*p+q = p+u.succ*q ↔ u*p = u*q := by
    rw [Nat.succ_mul, Nat.succ_mul]
    omega
  rw [mul,Nat.mul_left_cancel_iff hu]

-- The same advice can be given on h of n Heads trials and t of n Tails.
def Predictive (p q h t : Nat) := (h*p)*q > p*(t*q)

theorem advice (p q n : Nat) (a : 0 < p) (b : 0 < q) (h : 1 < n) :
    Multiplier p q (n*p) (1*q) n ∧ Predictive p q n 1 ∧
    ¬ Predictive p q 1 1 ∧ Multiplier (n*p) (n*q) (n*p) q n := by
  unfold Multiplier Predictive
  have lt := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos a b)
  simp only [Nat.one_mul] at *
  exact ⟨by ac_rfl, by rwa [Nat.mul_assoc], Nat.lt_irrefl _, by ac_rfl⟩

-- Count the returns of the same offered ticket in a fair panel.
def FairPrice (h t cost payout : Nat) := 0 < h+t ∧ h*payout = (h+t)*cost

theorem ticket :
    FairPrice 2 1 2 3 ∧ ¬ FairPrice 2 2 2 3 ∧ FairPrice 2 2 1 2 ∧
    (∃ stake, SureLoss 1 1 2 3 stake) ∧ ¬ (∃ stake, SureLoss 1 1 1 2 stake) := by
  rw [book_iff _ _ _ _ (by decide), book_iff _ _ _ _ (by decide)]
  unfold FairPrice
  decide

-- The four morning dream centers include a Heads Tuesday.
structure Dream where
  hm : Nat
  ht : Nat
  tm : Nat
  tt : Nat

def Fair (d : Dream) := SameShare (d.hm+d.ht) (d.tm+d.tt) 1 1
def Free (d : Dream) := d.hm*d.tt = d.ht*d.tm
def Full (d : Dream) := 0 < d.hm ∧ 0 < d.ht ∧ 0 < d.tm ∧ 0 < d.tt
def wake (d : Dream) : Centers := ⟨d.hm,d.tm,d.tt⟩

theorem lucid (d : Dream) (fair : Fair d) (free : Free d) (full : Full d) :
    Monday (wake d) 1 1 ∧ ¬ Awake (wake d) 1 1 := by
  rw [Fair,ratio_iff] at fair
  unfold Free at free
  have eq : d.hm + d.ht = d.tm + d.tt := by omega
  have hm : d.hm = d.tm := by
    apply Nat.eq_of_mul_eq_mul_right fair.1
    grind
  unfold Full at full
  rw [Monday,ratio_iff,Awake,ratio_iff]
  simp only [wake]
  omega

theorem extension (d : Dream) (fair : Fair d) :
    Awake (wake d) 1 1 ↔ d.ht = 0 := by
  rw [Fair,ratio_iff] at fair
  rw [Awake,ratio_iff]
  simp only [wake]
  omega

theorem recover (d : Dream) (fair : Fair d) (free : Free d) (full : Full d)
    (sym : TailsIndifference (wake d)) :
    Awake (wake d) 1 2 :=
  elga _ sym (lucid d fair free full).1

-- Transfer k units from the dream with no interview to the same outcome.
def move (d : Dream) (k : Nat) : Centers := ⟨d.hm+k,d.tm,d.tt⟩

theorem retention (d : Dream) (fair : Fair d) (k : Nat) :
    Awake (move d k) 1 1 ↔ k = d.ht := by
  rw [Fair,ratio_iff] at fair
  rw [Awake,ratio_iff]
  simp only [move]
  omega

theorem restore (d : Dream) (fair : Fair d) (sym : TailsIndifference (wake d)) :
    Monday (move d d.ht) 2 1 := by
  exact lewis _ sym ((retention d fair d.ht).mpr rfl)

def uniform : Dream := ⟨1,1,1,1⟩
theorem common_prior :
    Fair uniform ∧ Free uniform ∧ Full uniform ∧ TailsIndifference (wake uniform) ∧
    Awake (wake uniform) 1 2 ∧ Monday (wake uniform) 1 1 ∧
    Awake (move uniform 1) 1 1 ∧ Monday (move uniform 1) 2 1 ∧
    SameRise 1 1 2 1 2 := by
  unfold Fair Free Full TailsIndifference Awake Monday SameShare SameRise
  decide

theorem weakened (d : Dream) (fair : Fair d) (nonzero : 0 < d.ht) :
    (wake d).hm < (wake d).tm + (wake d).tt := by
  rw [Fair,ratio_iff] at fair
  simp only [wake]
  omega

theorem constrain (d : Dream) (fair : Fair d) (full : Full d) :
    Monday (wake d) 1 1 ↔ Free d := by
  refine ⟨?_,fun free => (lucid d fair free full).1⟩
  rw [Fair,ratio_iff] at fair
  rw [Monday,ratio_iff]
  simp only [wake]
  intro a
  have x : d.hm = d.tm := by omega
  have y : d.ht = d.tt := by omega
  unfold Free
  rw [x,y,Nat.mul_comm]

theorem contrasts :
    (let d : Dream := ⟨3,1,2,2⟩
     Fair d ∧ Full d ∧ ¬ Free d ∧ TailsIndifference (wake d) ∧
     Awake (wake d) 3 4 ∧ Monday (wake d) 3 2) ∧
    (let d : Dream := ⟨3,1,3,1⟩
     Fair d ∧ Full d ∧ Free d ∧ ¬ TailsIndifference (wake d) ∧
     Awake (wake d) 3 4 ∧ Monday (wake d) 1 1) := by
  dsimp only
  unfold Fair Full Free TailsIndifference Awake Monday SameShare
  decide

-- Use the same branch-preservation rule again after the day is learned.
def again (c : Centers) : Centers := ⟨c.hm,c.tm+c.tt,0⟩

theorem uniform_rule (d : Dream) (fair : Fair d) (sym : TailsIndifference (wake d)) :
    let c := move d d.ht
    Awake c 1 1 ∧ Monday (again c) 1 1 ∧ ¬ Monday c 1 1 := by
  intro c
  have a : Awake c 1 1 := (retention d fair d.ht).mpr rfl
  exact ⟨a,a,fun b => minimal_conflict.1 ⟨c,sym,b,a⟩⟩

end Exchange

end Philosophy.Arguments.SleepingBeauty
end
