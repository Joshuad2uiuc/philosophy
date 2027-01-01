module

public import Philosophy.Arguments.MereAddition.Reconstruction

/-!
# Parfit — Mere addition and the repugnant conclusion

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.MereAddition

/-!
## Alternative premises

Can a single scale with tolerance explain the two-step reversal?
-/

namespace Alternatives
open Reconstruction
def band (lo hi : Pop → Nat) (x y : Pop) := hi x < lo y
def prize (x y : Nat) := x+1 < y
theorem poets :
    ¬ prize 0 1 ∧ ¬ prize 1 0 ∧ ¬ prize 1 2 ∧ ¬ prize 2 1 ∧ prize 0 2 :=
  by unfold prize; decide

theorem compatible :
    Rungs (band (fun x => 2*total x) (fun x => 2*total x + 1)) := by
  have eq : band (fun x => 2*total x) (fun x => 2*total x + 1) = lower total := by
    funext x y
    apply propext
    change 2*total x + 1 < 2*total y ↔ total x < total y
    omega
  rw [eq]
  exact total_rungs

variable {lo hi : Pop → Nat}
theorem progress (r : Rungs (band lo hi)) (n k : Nat) (pos : 0 < n) :
    lo (A n k) < lo (B n k) := by
  have a := r.added n k pos
  have b := (r.regroup n k _).mp (r.equalized n k pos)
  unfold band at a b
  omega

theorem blocked (r : Rungs (band lo hi)) (ordered : ∀ x, lo x ≤ hi x)
    (n k : Nat) (pos : 0 < n) :
    ¬ band lo hi (B (n+n) k) (A n (k+1)) := by
  have a := progress r n (k+1) pos
  have b : lo (B n (k+1)) < lo (B (n+n) k) := progress r (n+n) k (by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans a b)) (ordered _))

theorem separation : ¬ ∃ l h : Pop → Nat, (∀ x, l x ≤ h x) ∧ rough = band l h := by
  rintro ⟨l,h,ord,e⟩
  have r := rough_rungs
  have loss := (two_step_reversal 1 0 (by decide)).2.2
  rw [e] at r loss
  exact blocked r ord 1 0 (by decide) loss
end Alternatives

/-!
## Boundary case

Can one large addition block Parfit’s two-step reversal without chaining nonworsening?
-/

namespace Boundary
open Reconstruction

-- One starting group and three new groups of its size. The last
-- argument in each intermediate state specifies one group's level.
inductive Scene
  | old (p : Pop)
  | four (n a b c d : Nat)
open Scene

def start (n k : Nat) := old (A n (k+1))
def finish (n k : Nat) := old (B (n+n) k)
def added (n k : Nat) := four n (k+5) 1 1 1
def divided (n k : Nat) := four n (k+3) (k+3) (k+3) (k+3)
def aggregate (income final count : Nat) := income + count < final + count*final
def individual (income final : Nat) := income - final < final - 1

theorem tests (k : Nat) :
    aggregate (k+5) (k+3) 3 ∧ (individual (k+5) (k+3) ↔ 0 < k) := by
  unfold aggregate individual
  omega

theorem large (h m : Nat) (high : 3 ≤ h) (many : h ≤ m) :
    aggregate h 2 m ∧ ¬individual h 2 := by
  unfold aggregate individual
  omega

def oneMove (w : Scene → Scene → Prop) (n k : Nat) (criterion : Prop) :=
  ¬w (added n k) (start n k) ∧
  (criterion → w (added n k) (divided n k)) ∧
  (∀ p, w p (divided n k) ↔ w p (finish n k))

theorem bypass (w : Scene → Scene → Prop) (tr : Trans w) (n k : Nat)
    (h : oneMove w n k (aggregate (k+5) (k+3) 3)) :
    ¬w (finish n k) (start n k) :=
  one_step (w := w) (a := start n k) (plus := added n k) (b := finish n k) tr h.1 ((h.2.2 _).mp (h.2.1 (tests k).1))

theorem higher (w : Scene → Scene → Prop) (tr : Trans w) (n k : Nat)
    (h : oneMove w n k (individual (k+5) (k+3))) (high : 0 < k) :
    ¬w (finish n k) (start n k) :=
  one_step (w := w) (a := start n k) (plus := added n k) (b := finish n k) tr h.1 ((h.2.2 _).mp (h.2.1 ((tests k).2.mpr high)))

-- Preserve the original rough order. Rate the new unequal split
-- alongside the starting point and any equal split with its reunion.
def proxy : Scene → Pop
  | old p => p
  | four n a b _ _ => if a = b then B (n+n) (a-3) else A n (a-4)
def rival (x y : Scene) := rough (proxy x) (proxy y)

theorem obstruction :
    Trans rival ∧ Rungs (fun x y => rival (old x) (old y)) ∧
    oneMove rival 1 0 (individual 5 3) ∧
    rival (finish 1 0) (start 1 0) ∧
    ¬oneMove rival 1 0 (aggregate 5 3 3) := by
  have tr : Trans rival := fun f g => rough_rungs.strict f g
  have rev : rival (finish 1 0) (start 1 0) := (two_step_reversal 1 0 (by decide)).2.2
  exact ⟨tr,rough_rungs,⟨rough_irrefl _,fun h => False.elim ((by decide : ¬ (5-3 < (3:Nat)-1)) h),
    fun _ => Iff.rfl⟩,rev,fun h => bypass rival tr 1 0 h rev⟩

def mid (n k : Nat) := four n (k+4) (k+4) 1 1
def carry (w : Scene → Scene → Prop) (n k : Nat) :=
  w (old (Plus n (k+1))) (old (Divided n (k+1))) →
    w (added n k) (mid n k)
def regroup (w : Scene → Scene → Prop) (n k : Nat) :=
  ∀ p, w (mid n k) p ↔ w (old (Plus (n+n) k)) p

theorem strict_path (w : Scene → Scene → Prop) (n k : Nat) (pos : 0 < n)
    (oldRules : Rungs (fun x y => w (old x) (old y))) (tr : Trans w)
    (background : carry w n k) (same : regroup w n k)
    (addition : ¬ w (added n k) (start n k)) :
    ¬w (finish n k) (start n k) := by
  have first := background (oldRules.equalized n (k+1) pos)
  have second : w (mid n k) (finish n k) :=
    (same _).mpr ((oldRules.regroup (n+n) k _).mp
      (oldRules.equalized (n+n) k (by omega)))
  exact fun lose => addition (tr first (tr second lose))

def grouped : Scene → Pop
  | old p => p
  | four n a b c _ =>
    if a = b then
      if b = c then B (n+n) (a-3) else Plus (n+n) (a-4)
    else A n (a-4)
def context (x y : Scene) := rough (grouped x) (grouped y)

theorem bystanders :
    Rungs (fun x y => context (old x) (old y)) ∧ Trans context ∧
    regroup context 1 0 ∧ ¬context (added 1 0) (start 1 0) ∧
    context (finish 1 0) (start 1 0) ∧ ¬carry context 1 0 := by
  have tr : Trans context := fun f g => rough_rungs.strict f g
  have rev : context (finish 1 0) (start 1 0) := (two_step_reversal 1 0 (by decide)).2.2
  have equal : regroup context 1 0 := fun _ => Iff.rfl
  have add : ¬context (added 1 0) (start 1 0) := rough_irrefl _
  exact ⟨rough_rungs,tr,equal,add,rev,fun c =>
    strict_path context 1 0 (by decide) rough_rungs tr c equal add rev⟩

def value : Scene → Nat
  | old p => total p
  | four n a b c d => n*(a+b+c+d)
def sumOrder (x y : Scene) := value x < value y

theorem positive (n k : Nat) (pos : 0 < n) :
    Rungs (fun x y => sumOrder (old x) (old y)) ∧ Trans sumOrder ∧
    regroup sumOrder n k ∧ ¬sumOrder (added n k) (start n k) ∧
    carry sumOrder n k ∧ oneMove sumOrder n k (aggregate (k+5) (k+3) 3) := by
  have add : ¬sumOrder (added n k) (start n k) := by
    simp [sumOrder,added,start,A,value,total,Nat.mul_add]
    omega
  refine ⟨total_rungs,fun h g => Nat.lt_trans h g,?_,add,?_,add,?_,?_⟩
  · intro p
    simp [sumOrder,mid,value,Plus,total,Nat.add_mul,Nat.mul_add]
    omega
  · intro _
    exact Nat.mul_lt_mul_of_pos_left (show k+5+1+1+1 < k+4+(k+4)+1+1 by omega) pos
  · intro _
    exact Nat.mul_lt_mul_of_pos_left
      (show k+5+1+1+1 < k+3+(k+3)+(k+3)+(k+3) by omega) pos
  · intro p
    simp [sumOrder,divided,finish,B,value,total,Nat.add_mul,Nat.mul_add]
    omega

def size : Scene → Nat
  | old (.uniform n _) => n
  | old (.split n _ _) => n+n
  | four n _ _ _ _ => n+n+(n+n)
def within (x y : Scene) := size x = size y ∧ sumOrder x y

theorem no_strict (n k : Nat) (pos : 0 < n) :
    Rungs (fun x y => within (old x) (old y)) ∧ Trans within ∧
    regroup within n k ∧ ¬within (added n k) (start n k) ∧
    carry within n k ∧ oneMove within n k (aggregate (k+5) (k+3) 3) ∧
    ¬within (finish n k) (start n k) ∧ ¬within (start n k) (finish n k) := by
  have tr : Trans within := fun h g => ⟨h.1.trans g.1,Nat.lt_trans h.2 g.2⟩
  obtain ⟨_,_,group,add,move,_,improve,rev⟩ := positive n k pos
  have base : Rungs (fun x y => within (old x) (old y)) := by
    refine ⟨fun h g => tr h g,?_,?_,?_⟩
    · exact fun i j h r => total_rungs.added i j h r.2
    · exact fun i j h => ⟨rfl,total_rungs.equalized i j h⟩
    · intro i j x
      exact and_congr Iff.rfl (total_rungs.regroup i j x)
  have noadd : ¬within (added n k) (start n k) := fun h => add h.2
  refine ⟨base,tr,fun x => and_congr Iff.rfl (group x),noadd,
    fun h => ⟨rfl,move h.2⟩,⟨noadd,fun h => ⟨rfl,improve h⟩,
    fun x => and_congr Iff.rfl (rev x)⟩,?_,?_⟩
  all_goals simp [within,size,finish,B,start,A] <;> omega

end Boundary

/-!
## Related arguments

Does a critical level save Parfit’s claim that adding worthwhile lives need not make things
worse?
-/

namespace Exchange
open Reconstruction Pop
structure Ledger where
  count : Nat
  welfare : Int

def people : Pop → Nat
  | uniform n _ => n
  | split n _ _ => n+n

def embed (p : Pop) : Ledger := ⟨people p, 2*(total p : Int)⟩
def value (c : Nat) (x : Ledger) := x.welfare - (x.count : Int) * (2*(c : Int))
def sharp (c : Nat) (x y : Ledger) := value c x < value c y

def pulled (R : Ledger → Ledger → Prop) (x y : Pop) := R (embed x) (embed y)

theorem shift (n k c : Nat) :
    value c (embed (Plus n k)) = value c (embed (A n k)) + n * (2-2*(c:Int)) := by
  simp [value, embed, A, Plus, total, people, Int.add_mul, Int.mul_add, Int.mul_sub,
    Int.mul_comm 2]
  omega

theorem threshold (n k c : Nat) (pos : 0 < n) :
    pulled (sharp c) (Plus n k) (A n k) ↔ 1 < c := by
  unfold pulled sharp
  rw [shift]
  have h : (0:Int) < n := by omega
  constructor
  · intro lt
    apply Classical.byContradiction; intro hc
    have := Int.mul_nonneg (Int.le_of_lt h) (show 0 ≤ 2-2*(c:Int) by omega)
    omega
  intro hc
  have := Int.mul_neg_of_pos_of_neg h (show 2-2*(c:Int) < 0 by omega)
  omega

theorem improve (n k c : Nat) (pos : 0 < n) :
    pulled (sharp c) (Plus n k) (Divided n k) := by
  have better := total_rungs.equalized n k pos
  unfold lower at better
  unfold pulled sharp value
  have e : (embed (Plus n k)).count = (embed (Divided n k)).count := rfl
  rw [e]
  simp only [embed]
  omega

theorem regrouped (n k c : Nat) :
    value c (embed (Divided n k)) = value c (embed (B n k)) := by
  simp [value, embed, Divided, B, people, total, Nat.add_mul]

theorem precise (c : Nat) :
    Rungs (pulled (sharp c)) ↔ c ≤ 1 := by
  constructor
  · intro r
    exact Nat.le_of_not_lt (fun h => r.added 1 0 (by decide)
      ((threshold 1 0 c (by decide)).mpr h))
  intro low
  exact ⟨fun h k => Int.lt_trans h k,
    fun n k pos h => Nat.not_lt_of_ge low ((threshold n k c pos).mp h),
    fun n k pos => improve n k c pos,
    fun n k p => by unfold pulled sharp; rw [regrouped]⟩

def added (s : Ledger) (n : Nat) (w : Int) : Ledger :=
  ⟨s.count+n,s.welfare + (n:Int)*w⟩

theorem delta (s : Ledger) (n c : Nat) (w : Int) :
    value c (added s n w) = value c s + (n:Int)*(w-2*(c:Int)) := by
  simp [added,value,Int.add_mul,Int.mul_sub]; omega

-- One suffering person at minus d half-units, against m at plus one each.
def sad (R : Ledger → Ledger → Prop) :=
  ∀ s (d : Nat), 0 < d → ∃ m : Nat, 0 < m ∧ R (added s m 1) (added s 1 (-(d:Int)))

theorem suffering (s : Ledger) (d c : Nat) (hi : 0 < c) :
    sharp c (added s (d+3) 1) (added s 1 (-(d:Int))) := by
  unfold sharp
  rw [delta, delta]
  have bound := Int.mul_le_mul_of_nonneg_left
    (show 1 - 2*(c:Int) ≤ -1 by omega) (show (0:Int) ≤ d by omega)
  simp [Int.add_mul] at *
  omega

theorem neutral (s : Ledger) (d m : Nat) (hd : 0 < d) (hm : 0 < m) :
    sharp 0 (added s 1 (-(d:Int))) (added s m 1) := by
  unfold sharp
  rw [delta,delta]
  simp; omega

theorem sad_iff (c : Nat) : sad (sharp c) ↔ 0 < c := by
  constructor
  · intro bad
    cases c with
    | zero =>
      obtain ⟨m,hm,lt⟩ := bad (embed (A 1 0)) 1 (by decide)
      exact False.elim (Int.lt_asymm lt (neutral _ _ _ (by decide) hm))
    | succ => omega
  exact fun hi s d _ => ⟨d+3,by omega,suffering s d c hi⟩

-- A direct version of the repugnant comparison at one half unit.
def flood (R : Ledger → Ledger → Prop) :=
  ∀ s : Ledger, ∀ bound, ∃ m, s.count < m ∧ bound < m ∧ R s ⟨m,m⟩

theorem flood_iff (c : Nat) : flood (sharp c) ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨m, hm, _, gain⟩ := h ⟨1,8⟩ 0
    change 1 < m at hm
    by_cases hc : c = 0
    · exact hc
    unfold sharp value at gain
    simp at gain
    have e := Int.mul_nonneg (show (0:Int) ≤ (m:Int)-1 by omega)
      (show 0 ≤ 2*(c:Int)-1 by omega)
    simp [Int.sub_mul,Int.mul_sub] at e
    omega
  rintro rfl s b
  refine ⟨s.count+b+s.welfare.toNat+1, by omega, by omega,?_⟩
  simp [sharp,value]; omega

-- The first argument is the worse one throughout.
def LEall (l h : Nat) (x y : Ledger) :=
  ∀ c : Nat, l ≤ c → c ≤ h → value c x ≤ value c y
def strict (l h : Nat) (x y : Ledger) :=
  LEall l h x y ∧ ¬LEall l h y x
def definite (l h : Nat) (x y : Ledger) :=
  ∀ c : Nat, l ≤ c → c ≤ h → sharp c x y

theorem transfer {l h : Nat} (live : l ≤ h) {x y : Ledger}
    (d : definite l h x y) : strict l h x y :=
  ⟨fun c a b => Int.le_of_lt (d c a b),fun back =>
    Int.not_le_of_gt (d l (by omega) live) (back l (by omega) live)⟩

theorem composite (l h : Nat) : Trans (strict l h) := by
  intro x y z a b
  exact ⟨fun c lo hi => Int.le_trans (a.1 c lo hi) (b.1 c lo hi),
    fun rev => a.2 (fun c lo hi => Int.le_trans (b.1 c lo hi) (rev c lo hi))⟩

theorem sharp_boundary (n k l h : Nat) (pos : 0 < n) (live : l ≤ h) :
    pulled (definite l h) (Plus n k) (A n k) ↔ 1 < l := by
  constructor
  · exact fun d => (threshold n k l pos).mp (d l (by omega) live)
  exact fun high c lo _ => (threshold n k c pos).mpr (by omega)

theorem boundary (n k l h : Nat) (pos : 0 < n) (live : l ≤ h) :
    pulled (strict l h) (Plus n k) (A n k) ↔ 1 ≤ l ∧ 1 < h := by
  constructor
  · rintro ⟨all,someLt⟩
    constructor
    · by_cases z : l = 0
      · have atZero := all 0 (by omega) (by omega)
        rw [shift] at atZero
        simp at atZero
        omega
      omega
    apply Classical.byContradiction; intro cap
    exact someLt (fun c _ hi => Int.le_of_not_gt (fun h' =>
      cap (Nat.lt_of_lt_of_le ((threshold n k c pos).mp h') hi)))
  rintro ⟨low,high⟩
  refine ⟨?_,fun back => Int.not_le_of_gt ((threshold n k h pos).mpr high)
    (back h live (by omega))⟩
  intro c lo hi
  rw [shift]
  have t := Int.mul_nonpos_of_nonneg_of_nonpos (show (0:Int) ≤ n by omega)
    (show 2-2*(c:Int) ≤ 0 by omega)
  omega

theorem rungs_range (l h : Nat) (live : l ≤ h) :
    Rungs (pulled (strict l h)) ↔ l = 0 ∨ h ≤ 1 := by
  constructor
  · intro r
    have n := mt (boundary 1 0 l h (by decide) live).mpr (r.added 1 0 (by decide))
    omega
  intro bounds
  refine ⟨fun a b => composite l h a b,
    fun n k pos lost => ?_, fun n k pos => transfer live
      (fun c _ _ => improve n k c pos), ?_⟩
  · have bad := (boundary n k l h pos live).mp lost
    omega
  intro n k p
  simp only [pulled, strict, LEall, regrouped]

theorem rung_indeterminate (l h : Nat) (live : l ≤ h) :
    Rungs (pulled (definite l h)) ↔ l ≤ 1 := by
  constructor
  · intro r
    exact Nat.le_of_not_lt (fun a => r.added 1 0 (by decide)
      ((sharp_boundary 1 0 l h (by decide) live).mpr a))
  intro low
  refine ⟨fun a b c lo hi => Int.lt_trans (a c lo hi) (b c lo hi),
    fun n k pos d => Nat.not_lt_of_ge low ((sharp_boundary n k l h pos live).mp d),
    fun n k pos c _ _ => improve n k c pos, ?_⟩
  intro n k p
  simp only [pulled, definite, sharp, regrouped]

theorem weak_addition (n k l h : Nat) (pos : 0 < n) (live : l ≤ h) :
    LEall l h (embed (A n k)) (embed (Plus n k)) ↔ h ≤ 1 := by
  constructor
  · intro weak
    exact Nat.le_of_not_lt (fun over =>
      Int.not_le_of_gt ((threshold n k h pos).mpr over) (weak h live (by omega)))
  intro bound c _ hi
  exact Int.le_of_not_gt (fun over => Nat.not_lt_of_ge (by omega)
    ((threshold n k c pos).mp over))

theorem no_suffering (s : Ledger) (h m d : Nat) (hd : 0 < d) (hm : 0 < m) :
    ¬ LEall 0 h (added s m 1) (added s 1 (-(d:Int))) :=
  fun all => Int.not_le_of_gt (neutral s d m hd hm) (all 0 (by omega) (by omega))

theorem range_sad (l h : Nat) (live : l ≤ h) : sad (strict l h) ↔ 0 < l := by
  constructor
  · intro bad
    obtain ⟨m,hm,less⟩ := bad ⟨1,8⟩ 1 (by decide)
    by_cases z : l = 0
    · subst l; exact False.elim (no_suffering _ _ _ _ (by decide) hm less.1)
    omega
  exact fun high s d _ =>
    ⟨d+3,by omega,transfer live (fun c lo _ => suffering s d c (by omega))⟩

theorem either_at_each (h : Nat) (live : 0 < h) :
    (∀ c, c ≤ h → flood (sharp c) ∨ sad (sharp c)) ∧
    ¬(∀ c, c ≤ h → flood (sharp c)) ∧ ¬(∀ c, c ≤ h → sad (sharp c)) ∧
    ¬(flood (strict 0 h) ∨ sad (strict 0 h)) := by
  refine ⟨fun c _ => ?_, ?_, ?_, ?_⟩
  · rw [flood_iff, sad_iff]; omega
  · exact fun all => Nat.ne_of_gt live ((flood_iff h).mp (all h (by omega)))
  · exact fun all => Nat.lt_irrefl 0 ((sad_iff 0).mp (all 0 (by omega)))
  rintro (bad|bad)
  · obtain ⟨m, hm, _, gain⟩ := bad ⟨1,8⟩ 0
    change 1 < m at hm
    have inc := gain.1 1 (by omega) (by omega)
    simp [value] at inc
    omega
  exact Nat.lt_irrefl 0 ((range_sad 0 h (by omega)).mp bad)

theorem three_against_one (s : Ledger) :
    let good := added s 3 1
    let bad := added s 1 (-1)
    value 1 good = value 1 bad ∧
    ¬LEall 0 2 good bad ∧ ¬LEall 0 2 bad good ∧
    strict 1 2 good bad ∧ ¬definite 1 2 good bad := by
  dsimp only
  have atOne : value 1 (added s 3 1) = value 1 (added s 1 (-1)) := by
    rw [delta,delta]; omega
  have atTwo : value 2 (added s 3 1) < value 2 (added s 1 (-1)) := by
    rw [delta,delta]; omega
  refine ⟨atOne,no_suffering s 2 3 1 (by decide) (by decide),
    fun rev => Int.not_le_of_gt atTwo (rev 2 (by decide) (by decide)),
    ⟨?_,fun rev => Int.not_le_of_gt atTwo (rev 2 (by decide) (by decide))⟩,?_⟩
  · intro c lo hi
    have : c = 1 ∨ c = 2 := by omega
    rcases this with rfl|rfl <;> omega
  exact fun d => Int.ne_of_lt (d 1 (by decide) (by decide)) atOne

def goodLife (h : Nat) (w : Int) := 2*(h:Int) < w

theorem above_range (s : Ledger) (l h m d : Nat) (live : l ≤ h)
    (hm : 0 < m) (hd : 0 < d) (z : Int) (high : goodLife h z) :
    definite l h s (added s m z) ∧
    strict l h (added s 1 (-(d:Int))) (added s m z) := by
  have win : definite l h s (added s m z) := by
    intro c _ hi
    unfold sharp
    rw [delta]
    unfold goodLife at high
    have := Int.mul_pos (show (0:Int) < m by omega) (show 0 < z-2*(c:Int) by omega)
    omega
  refine ⟨win,transfer live ?_⟩
  intro c lo hi
  apply Int.lt_trans _ (win c lo hi)
  rw [delta]; simp; omega

theorem higher_plus (n k h q : Nat) (pos : 0 < n) (admit : goodLife h (2*(q:Int))) :
    ¬pulled (strict 0 h) (split n (k+4) q) (A n k) ∧
    (pulled (strict 0 h) (split n (k+4) q) (Divided n k) ↔ q < k+2) := by
  have e : embed (split n (k+4) q) = added (embed (A n k)) n (2*q) := by
    simp [embed,A,added,people,total,Int.mul_add,Int.mul_left_comm]
  constructor
  · unfold pulled
    rw [e]
    intro bad
    exact Int.not_le_of_gt ((above_range _ 0 h n 1 (by omega) pos (by decide)
      _ admit).1 0 (by omega) (by omega)) (bad.1 0 (by omega) (by omega))
  have comparison (c : Nat) :
      value c (embed (split n (k+4) q)) < value c (embed (Divided n k)) ↔ q < k+2 := by
    have natLt : total (split n (k+4) q) < total (Divided n k) ↔ q < k+2 := by
      simp only [Divided,total,←Nat.mul_add]
      rw [Nat.mul_lt_mul_left pos]; omega
    unfold value
    simp only [embed, people, Divided] at *
    omega
  constructor
  · rintro ⟨_,notAll⟩
    apply Classical.byContradiction
    intro no
    exact notAll (fun c _ _ => Int.le_of_not_gt (fun lt => no ((comparison c).mp lt)))
  exact fun yes => transfer (by omega) (fun c _ _ => (comparison c).mpr yes)

theorem local_return (n k h : Nat) (pos : 0 < n) :
    ¬pulled (strict 0 h) (B n k) (A n k) ∧
    ¬pulled (definite 0 h) (B n k) (A n k) :=
  ⟨local_paradox ((rungs_range 0 h (by omega)).mpr (.inl rfl)) n k pos,
    local_paradox ((rung_indeterminate 0 h (by omega)).mpr (by decide)) n k pos⟩

theorem new_step (n k h : Nat) (pos : 0 < n) (room : h ≤ k) :
    goodLife h (2*((h+1:Nat):Int)) ∧
    pulled (strict 0 h) (A n k) (B n k) := by
  have ok : goodLife h (2*((h+1:Nat):Int)) := by unfold goodLife; omega
  have hi := higher_plus n k h (h+1) pos ok
  have summed := above_range (embed (A n k)) 0 h n 1 (by omega) pos (by decide) _ ok
  have lift : pulled (strict 0 h) (A n k) (split n (k+4) (h+1)) := by
    have eq : embed (split n (k+4) (h+1)) =
        added (embed (A n k)) n (2*((h+1:Nat):Int)) := by
      simp [embed,A,added,people,total,Int.mul_add,Int.mul_left_comm]; omega
    unfold pulled; rw [eq]
    exact transfer (by omega) summed.1
  have old := (rungs_range 0 h (by omega)).mpr (.inl rfl)
  exact ⟨ok,(old.regroup n k _).mp (old.strict lift (hi.2.mpr (by omega)))⟩

theorem admissible (k h : Nat) :
    (∃ q : Nat, goodLife h (2*(q:Int)) ∧ q < k+2) ↔ h ≤ k := by
  unfold goodLife
  constructor
  · rintro ⟨q,a,b⟩; omega
  exact fun _ => ⟨h+1,by omega,by omega⟩

theorem endpoint :
    ¬goodLife 2 2 ∧
    pulled (strict 0 2) (A 1 0) (B 1 0) ∧
    ¬pulled (definite 0 2) (A 1 0) (B 1 0) ∧
    ¬LEall 0 3 (embed (A 1 1)) (embed (B 2 0)) ∧
    ¬LEall 0 3 (embed (B 2 0)) (embed (A 1 1)) := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_⟩
  · unfold goodLife; decide
  · intro c lo hi
    simp [value,embed,people,total,A,B]; omega
  · intro rev
    have bad := rev 0 (by decide) (by decide)
    simp [value,embed,people,total,A,B] at bad
  · intro rev
    have bad := rev 2 (by decide) (by decide)
    simp [sharp,value,embed,people,total,A,B] at bad
  · intro rev
    have bad := rev 3 (by decide) (by decide)
    simp [value,embed,people,total,A,B] at bad
  intro rev
  have bad := rev 0 (by decide) (by decide)
  simp [value,embed,people,total,A,B] at bad

-- A sufficient bound in terms of total welfare admits heterogeneous groups.
def join (s t : Ledger) : Ledger := ⟨s.count+t.count, s.welfare+t.welfare⟩

theorem groups (s g b : Ledger) (l h : Nat) (live : l ≤ h)
    (above : (g.count:Int) * (2*(h:Int)) < g.welfare) (bad : b.welfare < 0) :
    strict l h (join s b) (join s g) := by
  apply transfer live
  intro c lo hi
  have le := Int.mul_le_mul_of_nonneg_left (show 2*(c:Int) ≤ 2*(h:Int) by omega)
    (show (0:Int) ≤ g.count by omega)
  have pos := Int.mul_nonneg (show (0:Int) ≤ b.count by omega)
    (show 0 ≤ 2*(c:Int) by omega)
  simp [sharp, value, join, Int.add_mul]
  omega

theorem no_sad_repair (n k l h : Nat) (pos : 0 < n) (live : l ≤ h)
    (avoid : ¬sad (strict l h)) : ¬pulled (strict l h) (B n k) (A n k) := by
  have z : l = 0 := by
    rw [range_sad l h live] at avoid
    omega
  subst l
  exact (local_return n k h pos).1

theorem converse_fails :
    Rungs (pulled (strict 1 1)) ∧ sad (strict 1 1) ∧
      ¬Rungs (pulled (strict 1 2)) ∧ Rungs (pulled (definite 1 2)) := by
  rw [rungs_range 1 1 (by decide), range_sad 1 1 (by decide),
    rungs_range 1 2 (by decide), rung_indeterminate 1 2 (by decide)]
  decide

theorem half_margin (n k c : Nat) (q : Int) :
    value c (embed (Divided n k)) =
    value c (added (embed (A n k)) n q) + n * (2*(k:Int)+4-q) := by
  rw [delta]
  simp [value, embed, A, Divided, total, people, Int.add_mul, Int.mul_add, Int.mul_sub,
    Int.mul_comm 2, ←Int.mul_assoc]
  omega

theorem half_transfer (n k h : Nat) (q : Int) (pos : 0 < n) :
    strict 0 h (added (embed (A n k)) n q) (embed (Divided n k)) ↔
      q < 2*(k:Int)+4 := by
  constructor
  · intro win
    apply Classical.byContradiction
    intro high
    apply win.2
    intro c _ _
    rw [half_margin n k c q]
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0:Int) ≤ n by omega)
      (show 2*(k:Int)+4-q ≤ 0 by omega)
    omega
  intro gain
  apply transfer (by omega)
  intro c _ _
  unfold sharp
  rw [half_margin n k c q]
  have := Int.mul_pos (show (0:Int) < n by omega) (show 0 < 2*(k:Int)+4-q by omega)
  omega

theorem admissible_halves (n k h : Nat) (pos : 0 < n) :
    (∃ q : Int, goodLife h q ∧
      strict 0 h (added (embed (A n k)) n q) (embed (Divided n k))) ↔ h ≤ k+1 := by
  simp only [half_transfer n k h _ pos, goodLife]
  constructor
  · rintro ⟨q,hg,ht⟩; omega
  exact fun _ => ⟨2*(h:Int)+1, by omega, by omega⟩

theorem half_witness :
    ¬(∃ q : Nat, goodLife 1 (2*(q:Int)) ∧ q < 0+2) ∧
    goodLife 1 3 ∧
    strict 0 1 (embed (A 1 0)) (added (embed (A 1 0)) 1 3) ∧
    strict 0 1 (added (embed (A 1 0)) 1 3) (embed (Divided 1 0)) ∧
    pulled (strict 0 1) (A 1 0) (B 1 0) := by
  have hg : goodLife 1 3 := by unfold goodLife; decide
  have more := transfer (by decide) (above_range (embed (A 1 0)) 0 1 1 1
    (by decide) (by decide) (by decide) 3 hg).1
  have eq := (half_transfer 1 0 1 3 (by decide)).mpr (by decide)
  have old := (rungs_range 0 1 (by decide)).mpr (.inl rfl)
  exact ⟨by rw [admissible]; decide,hg,more,eq,(old.regroup 1 0 _).mp
    (composite 0 1 more eq)⟩

end Exchange

end Philosophy.Arguments.MereAddition
end
