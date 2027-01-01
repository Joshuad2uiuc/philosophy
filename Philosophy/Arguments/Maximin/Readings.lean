module

public import Philosophy.Arguments.Maximin.Reconstruction

/-!
# Rawls — Maximin in the original position

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Maximin

/-!
## Alternative premises

Does making gains beyond a guarantee less valuable reconcile equal expected utility with
maximin?
-/

namespace Alternatives
open Reconstruction
def scale (k x : Nat) := k * min x 6 + (x - 6)
def rank (u : Nat → Nat) (a b : Plan Bool) :=
  Robust equalDraw (fun s => u (a s)) (fun s => u (b s))

theorem threshold (k g : Nat) :
    (rank (scale k) (package 6 6) (package 1 (6+g)) ↔ g ≤ 5*k) ∧
    (rank (scale k) (package 1 (6+g)) (package 6 6) ↔ 5*k ≤ g) := by
  simp [rank,equal_means,package,scale]
  omega

theorem same_menu :
    rank (scale 1) (package 1 15) (package 6 6) ∧
    ¬ rank (scale 1) (package 6 6) (package 1 15) ∧
    rank (scale 2) (package 6 6) (package 1 15) ∧
    ¬ rank (scale 2) (package 1 15) (package 6 6) :=
  ⟨(threshold 1 9).2.mpr (by decide), mt (threshold 1 9).1.mp (by decide),
    (threshold 2 9).1.mpr (by decide), mt (threshold 2 9).2.mp (by decide)⟩

theorem larger_prize (k : Nat) :
    ∃ p, Maximin (package 6 6) (package 1 p) ∧
      ¬ Maximin (package 1 p) (package 6 6) ∧
      rank (scale k) (package 1 p) (package 6 6) ∧
      ¬ rank (scale k) (package 6 6) (package 1 p) := by
  let g := 5*k+1
  obtain ⟨safe,no,_⟩ := crossing 6 1 (6+g) (by decide) (by omega)
  exact ⟨6+g,safe,no,(threshold k g).2.mpr (by omega),mt (threshold k g).1.mp (by omega)⟩

theorem no_scale :
    ¬ ∃ u, ∀ a b, rank u a b ↔ Maximin a b := by
  rintro ⟨u,h⟩
  have min00 : Worst (package 0 0) false := by intro s; cases s <;> decide
  have min01 : Worst (package 0 1) false := by intro s; cases s <;> decide
  have min11 : Worst (package 1 1) false := by intro s; cases s <;> decide
  have tie := (h _ _).mpr ((minima min00 min01).mpr (by decide))
  have gap := mt (h _ _).mp (mt (minima min00 min11).mp (by decide))
  simp [rank,equal_means,package] at tie gap
  omega

end Alternatives

/-!
## Boundary case

When does ruling out inadequate guarantees select exactly the maximin options?
-/

namespace Boundary
open Reconstruction
variable {I S : Type} (menu : I → Plan S)
def passes (k : Nat) (i : I) := floorAt (menu i) k 1
def best (i : I) := ∀ j, Maximin (menu i) (menu j)
def restricted (k : Nat) (c : Beliefs S) (i : I) :=
  passes menu k i ∧ ∀ j, passes menu k j → Robust c (menu i) (menu j)

theorem filter (k : Nat) (existsGood : ∃ i, passes menu k i) :
    (∀ i, passes menu k i ↔ best menu i) ↔
    ∀ i j, passes menu k i → passes menu k j → Maximin (menu i) (menu j) := by
  constructor
  · exact fun h i j a _ => (h i).mp a j
  · intro tie i
    constructor
    · intro a j n d hd b
      by_cases q : passes menu k j
      · exact tie i j a q n d hd b
      intro s
      have safe : k ≤ menu i s := by simpa using a s
      apply Classical.byContradiction
      intro bad
      apply q
      intro t
      by_cases ge : k ≤ menu j t
      · simpa using ge
      exact False.elim (bad (Nat.le_trans (b t) (Nat.mul_le_mul_left d (by omega))))
    · obtain ⟨j,h⟩ := existsGood
      exact fun good => good j k 1 (by decide) h

theorem retrospective (i : I) (x : S) (win : best menu i) (worst : Worst (menu i) x) :
    ∀ j, passes menu (menu i x) j ↔ best menu j := by
  intro j
  constructor
  · intro h a n d pos bound s
    have k : menu i x ≤ menu j s := by simpa using h s
    exact Nat.le_trans (win a n d pos bound x) (Nat.mul_le_mul_left d k)
  · exact fun h => h i _ 1 (by decide) (fun s => by simpa using worst s)

def choices (a b : Plan Bool) : Bool → Plan Bool := fun i => if i then a else b

theorem two_floors (u v : Plan Bool) :
    Maximin u v ↔ min (v false) (v true) ≤ min (u false) (u true) := by
  have low (w : Plan Bool) : floorAt w (min (w false) (w true)) 1 := by
    intro i
    cases i <;> simp <;> omega
  constructor
  · intro h
    have a := h _ 1 (by decide) (low v)
    exact Nat.le_min.mpr ⟨by simpa using a false,by simpa using a true⟩
  · intro h n d _ b i
    have l : n ≤ d * min (v false) (v true) := by
      rcases Nat.le_total (v false) (v true) with r | r
      · rw [Nat.min_eq_left r]; exact b false
      · rw [Nat.min_eq_right r]; exact b true
    have q : min (u false) (u true) ≤ u i := by cases i <;> omega
    exact Nat.le_trans l (Nat.mul_le_mul_left d (Nat.le_trans h q))

def first := choices (package 6 6) (package 1 15)
def second := choices (package 6 20) (package 7 7)

theorem initial :
    (∀ i, passes first 6 i ↔ best first i) ∧
    (∀ i, restricted first 6 equalDraw i ↔ best first i) ∧
    Robust equalDraw (first false) (first true) ∧ ¬ Robust mixed (first false) (first true) := by
  refine ⟨?_,?_,two_institutions.2.2.1,two_institutions.2.1⟩
  all_goals simp [restricted,passes,first,choices,package,best,two_floors,equal_means,
    floorAt,Bool.forall_bool]

theorem fork :
    (∀ i, passes second 6 i) ∧ (∀ i, best second i ↔ i = false) ∧
    (∀ i, restricted second 6 equalDraw i ↔ i = true) ∧
    ¬ (∃ i, passes second 8 i) ∧ ¬ (∃ i, restricted second 8 equalDraw i) := by
  simp [restricted,passes,second,choices,package,best,two_floors,equal_means,
    floorAt,Bool.forall_bool,Bool.exists_bool]

theorem fixed_limit :
    let third := choices (package 6 6) (package 7 7)
    ¬ ∃ k, (∀ i, passes first k i ↔ best first i) ∧
      (∀ i, passes third k i ↔ best third i) := by
  rintro third ⟨k,a,b⟩
  have h := (a true).mpr (by simp [best,first,choices,two_floors,package,Bool.forall_bool])
  have bad := (b true).mp h false
  simp [third,choices,package,two_floors] at bad

theorem equal_floor :
    let tie := choices (package 6 6) (package 6 15)
    (∀ i, passes tie 6 i ∧ best tie i) ∧ ¬ restricted tie 6 equalDraw true := by
  simp [restricted,passes,choices,package,best,two_floors,equal_means,
    floorAt,Bool.forall_bool]
/-- Rawls's illustrative monetary amounts translated upward by eight. -/
inductive Three where | a | b | c
open Three

def row (x y z : Nat) : Plan Three
  | a => x
  | b => y
  | c => z

def table : Three → Plan Three
  | a => row 1 16 20
  | b => row 0 15 22
  | c => row 13 14 16

theorem rawls_table :
    best table c ∧
    (∀ i, passes table 8 i ↔ i = c) ∧
    ∀ i, i ≠ c → Robust (fixed [a,b,c]) (table c) (table i) ∧
      ¬ Robust (fixed [a,b,c]) (table i) (table c) := by
  have low (i : Three) : Worst (table i) a := by
    intro j
    cases i <;> cases j <;> decide
  refine ⟨fun i => (minima (low c) (low i)).mpr (by cases i <;> decide),?_,?_⟩
  · intro i
    cases i with
    | a => exact ⟨fun h => False.elim ((by decide : ¬8 ≤ 1*1) (h a)),fun h => by cases h⟩
    | b => exact ⟨fun h => False.elim ((by decide : ¬8 ≤ 1*0) (h a)),fun h => by cases h⟩
    | c => exact ⟨fun _ => rfl,fun _ j => by cases j <;> decide⟩
  · intro i other
    rw [fixed_prior _ (by simp), fixed_prior _ (by simp)]
    cases i with
    | a | b => decide
    | c => exact False.elim (other rfl)

end Boundary

/-!
## Related arguments

Does giving each life an equal chance mean weighting each social position equally?
-/

namespace Exchange
open Reconstruction

variable {P R : Type}
def roles (f : P → R) (C : Beliefs P) : Beliefs R :=
  fun ys => ∃ xs, C xs ∧ xs.map f = ys

theorem total (f : P → R) (u : Plan R) (xs : List P) :
    sum (u ∘ f) xs = sum u (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sum,ih]

theorem transfer (f : P → R) (C : Beliefs P) (u v : Plan R) :
    Robust C (u ∘ f) (v ∘ f) ↔ Robust (roles f C) u v := by
  have step (w : Plan R) (n d : Nat) :
      secure C (w ∘ f) n d ↔ secure (roles f C) w n d := by
    constructor
    · rintro s _ ⟨xs,ok,rfl⟩
      simpa only [List.length_map, total] using s xs ok
    intro s xs ok
    simpa only [List.length_map, total] using s _ ⟨xs,ok,rfl⟩
  simp only [Robust,step]

theorem cover (f : P → R) (all : ∀ r, ∃ i, f i = r) (u v : Plan R) :
    Maximin (u ∘ f) (v ∘ f) ↔ Maximin u v := by
  have lift (w : Plan R) (n d : Nat) : floorAt (w ∘ f) n d ↔ floorAt w n d := by
    constructor
    · intro h r
      obtain ⟨i,rfl⟩ := all r
      exact h i
    exact fun h i => h (f i)
  simp only [Maximin,lift]

theorem relevant [DecidableEq R] (f : P → R) (all : ∀ r, ∃ i, f i = r)
    (C : Beliefs P) :
    (∀ u v : Plan R, bounded u → bounded v →
      (Robust C (u ∘ f) (v ∘ f) ↔ Maximin (u ∘ f) (v ∘ f))) ↔
    Concentrates (roles f C) := by
  simp only [transfer,cover f all]
  exact exact_beliefs _

inductive Citizen where | ann | bea | cy deriving DecidableEq
open Citizen

def job : Citizen → Bool | ann => false | bea => false | cy => true
def people := [ann,bea,cy]
def guarantee := package 6 6
def wager := package 1 15

theorem occupants (xs : List P) (live : xs ≠ []) (f : P → R) (u v : Plan R) :
    Robust (fixed xs) (u ∘ f) (v ∘ f) ↔ Robust (fixed (xs.map f)) u v := by
  rw [fixed_prior _ live, fixed_prior _ (by simpa using live), total, total]

theorem division :
    Robust equalDraw wager guarantee ∧ ¬Robust equalDraw guarantee wager ∧
    Robust (fixed people) (guarantee ∘ job) (wager ∘ job) ∧
    ¬Robust (fixed people) (wager ∘ job) (guarantee ∘ job) ∧
    Robust (fixed (people.map job)) guarantee wager ∧
    Maximin (guarantee ∘ job) (wager ∘ job) ∧ ¬Maximin (wager ∘ job) (guarantee ∘ job) := by
  have onto : ∀ r, ∃ i, job i = r := by rintro (_|_); exact ⟨ann,rfl⟩; exact ⟨cy,rfl⟩
  simp only [equal_means,fixed_prior people (by decide),
    fixed_prior (people.map job) (by decide),cover job onto]
  obtain ⟨max,rev,_⟩ := crossing 6 1 15 (by decide) (by decide)
  exact ⟨by decide,by decide,by decide,by decide,by decide,max,rev⟩

def ballot (r : Bool) := package (if r then 0 else 1) (if r then 1 else 0)
def number (xs : List Bool) (r : Bool) := sum (ballot r) xs

theorem aggregate (xs : List Bool) (u : Plan Bool) :
    sum u xs = number xs false * u false + number xs true * u true := by
  unfold number
  induction xs with
  | nil => simp [sum]
  | cons r xs ih =>
    cases r <;> simp [sum,ih,ballot,package,Nat.add_mul] at * <;> omega

theorem agreement (xs : List Bool) (live : xs ≠ []) :
    (∀ u v, Robust (fixed xs) u v ↔ Robust equalDraw u v) ↔
    number xs false = number xs true := by
  simp only [fixed_prior xs live,equal_means]
  constructor
  · intro h
    exact Nat.le_antisymm ((h (ballot true) (ballot false)).mpr (by decide))
      ((h (ballot false) (ballot true)).mpr (by decide))
  intro equal u v
  have pos : 0 < number xs true := by
    have count := aggregate xs (fun _ => 1)
    rw [constant_sum] at count
    have len := List.length_pos_iff.mpr live
    simp at count
    omega
  rw [aggregate, aggregate xs u, equal, ←Nat.mul_add, ←Nat.mul_add]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h pos,Nat.mul_le_mul_left _⟩

def former := [ann,cy]

theorem changed_roster :
    Robust (fixed former) (wager ∘ job) (guarantee ∘ job) ∧
    ¬Robust (fixed former) (guarantee ∘ job) (wager ∘ job) ∧
    ¬Robust (fixed people) (wager ∘ job) (guarantee ∘ job) ∧
    (∀ u v, Robust (fixed (former.map job)) u v ↔ Robust equalDraw u v) ∧
    ¬(∀ u v, Robust (fixed (people.map job)) u v ↔ Robust equalDraw u v) := by
  simp only [fixed_prior former (by decide), fixed_prior people (by decide),
    agreement (former.map job) (by decide),agreement (people.map job) (by decide)]
  decide

def pair : Bool → List Citizen
  | false => [ann,bea]
  | true => [cy,cy]

def grouped (C : Beliefs Bool) : Beliefs Citizen :=
  fun ys => ∃ xs, C xs ∧ xs.flatMap pair = ys

def pooled (u : Plan Citizen) : Plan Bool := fun r => sum u (pair r)

theorem pooled_sum (u : Plan Citizen) (xs : List Bool) :
    sum u (xs.flatMap pair) = sum (pooled u) xs ∧
    (xs.flatMap pair).length = 2 * xs.length := by
  induction xs with
  | nil => simp [sum]
  | cons r xs ih =>
    cases r <;> simp [pair,sum,pooled, ih.1,ih.2] <;> omega

theorem reduced (C : Beliefs Bool) (u v : Plan Citizen) :
    Robust (grouped C) u v ↔ Robust C (pooled u) (pooled v) := by
  have sec (w : Plan Citizen) (n d : Nat) :
      secure (grouped C) w n d ↔ secure C (pooled w) (n*2) d := by
    constructor
    · intro h xs ok
      have ht := h _ ⟨xs,ok,rfl⟩
      rw [(pooled_sum w xs).1,(pooled_sum w xs).2,←Nat.mul_assoc] at ht
      exact ht
    rintro h _ ⟨xs,ok,rfl⟩
    rw [(pooled_sum w xs).1,(pooled_sum w xs).2,←Nat.mul_assoc]
    exact h xs ok
  constructor
  · intro h n d pos g xs ok
    have twice := (sec u n (2*d)).mp (h n (2*d) (by omega) ((sec v n (2*d)).mpr (by
      intro ys yes
      rw [Nat.mul_comm n 2,Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (g ys yes)))) xs ok
    rw [Nat.mul_comm n 2,Nat.mul_assoc,Nat.mul_assoc] at twice
    exact Nat.le_of_mul_le_mul_left twice (by decide)
  exact fun h n d pos g => (sec u n d).mpr (h _ _ pos ((sec v n d).mp g))

theorem mixed_roles (u v : Plan Citizen) :
    Robust (grouped mixed) u v ↔ Maximin (pooled u) (pooled v) := by
  have bd (p : Plan Bool) : bounded p := by
    exact ⟨p false + p true,by intro b; cases b <;> omega⟩
  rw [reduced,robust_iff mixed_rich (bd _) (bd _)]

def separated : Plan Citizen | ann => 1 | bea => 11 | cy => 6
def level : Plan Citizen := fun _ => 6

theorem dispersion :
    Robust (fixed people) separated level ∧ Robust (fixed people) level separated ∧
    Robust (grouped mixed) separated level ∧ Robust (grouped mixed) level separated ∧
    Maximin level separated ∧ ¬Maximin separated level := by
  have eq : pooled separated = pooled level := by funext i; cases i <;> rfl
  have low : Worst separated ann := by intro i; cases i <;> decide
  have flat : Worst level ann := fun _ => Nat.le_refl _
  rw [fixed_prior _ (by decide),fixed_prior _ (by decide),mixed_roles,mixed_roles,
    eq,minima flat low,minima low flat]
  exact ⟨by decide,by decide,fun _ _ _ => id,fun _ _ _ => id,by decide,by decide⟩

theorem coarse (u v : Plan Bool) :
    Robust (grouped mixed) (u ∘ job) (v ∘ job) ↔ Maximin (u ∘ job) (v ∘ job) := by
  have all : ∀ r, ∃ i, job i = r := by rintro (_|_); exact ⟨ann,rfl⟩; exact ⟨cy,rfl⟩
  have scale (w : Plan Bool) (x : Bool) : pooled (w ∘ job) x = 2*w x := by
    cases x <;> simp [pooled,pair,sum,job,Nat.two_mul]
  have bottom (w : Plan Bool) : ∃ x, Worst w x := by
    by_cases h : w false ≤ w true
    · exact ⟨false,by intro b;cases b <;> omega⟩
    exact ⟨true,by intro b;cases b <;> omega⟩
  have preserved (w : Plan Bool) (x : Bool) (lo : Worst w x) : Worst (pooled (w ∘ job)) x :=
    fun y => by rw [scale,scale]; exact Nat.mul_le_mul_left 2 (lo y)
  obtain ⟨x,hx⟩ := bottom u
  obtain ⟨y,hy⟩ := bottom v
  rw [mixed_roles,cover job all,minima hx hy,minima (preserved _ _ hx) (preserved _ _ hy),
    scale,scale]
  omega

theorem who_counts : Concentrates (roles job (grouped mixed)) ∧ ¬Concentrates (grouped mixed) := by
  refine ⟨(relevant job ?_ _).mp (fun u v _ _ => coarse u v),?_⟩
  · rintro (_|_); exact ⟨ann,rfl⟩; exact ⟨cy,rfl⟩
  intro rich
  have b : bounded separated := ⟨11,by intro i;cases i <;> decide⟩
  have c : bounded level := ⟨6,fun _ => Nat.le_refl _⟩
  exact dispersion.2.2.2.2.2 ((robust_iff rich b c).mp dispersion.2.2.1)

def representative (x : Nat) : Plan Citizen := package x 6 ∘ job

theorem no_representative (x : Nat) :
    ¬(Robust (fixed people) (representative x) separated ∧
      Robust (fixed people) separated (representative x) ∧
      Maximin separated (representative x)) := by
  rw [fixed_prior _ (by decide),fixed_prior _ (by decide)]
  rintro ⟨a,b,c⟩
  have e : x = 6 := by
    simp [people, sum, representative, separated, job, package] at a b
    omega
  subst x
  have eq : representative 6 = level := by funext i; cases i <;> rfl
  rw [eq] at c
  exact dispersion.2.2.2.2.2 c

def least (u : Plan Citizen) := package (min (u ann) (u bea)) (u cy)

theorem lower_representative (u v : Plan Citizen) :
    Maximin (least u) (least v) ↔ Maximin u v := by
  have reduction (w : Plan Citizen) (n d : Nat) :
      floorAt (least w) n d ↔ floorAt w n d := by
    by_cases cmp : w ann ≤ w bea
    · have h := Nat.mul_le_mul_left d cmp
      simp [floorAt,least,package,Nat.min_eq_left cmp]
      refine ⟨fun ⟨x,y⟩ i => ?_,fun k => ⟨k ann,k cy⟩⟩
      cases i <;> omega
    have h := Nat.mul_le_mul_left d (Nat.le_of_not_ge cmp)
    simp [floorAt,least,package,Nat.min_eq_right (Nat.le_of_not_ge cmp)]
    refine ⟨fun ⟨x,y⟩ i => ?_,fun k => ⟨k bea,k cy⟩⟩
    cases i <;> omega
  simp only [Maximin,reduction]

def emptyLabel : Citizen → Bool := fun _ => true

theorem unoccupied :
    Maximin (wager ∘ emptyLabel) (guarantee ∘ emptyLabel) ∧
    ¬Maximin wager guarantee := by
  refine ⟨?_,(crossing 6 1 15 (by decide) (by decide)).2.1⟩
  intro n d _ h i
  exact Nat.le_trans (h i) (Nat.mul_le_mul_left d (show 6 ≤ 15 by decide))

def moved : Citizen → Bool | ann => false | _ => true

theorem two_assignments (xs : List P) (live : xs ≠ []) (f g : P → R) (u v : Plan R) :
    Robust (fixed xs) (u ∘ f) (v ∘ g) ↔ sum v (xs.map g) ≤ sum u (xs.map f) := by
  rw [fixed_prior _ live, total, total]

theorem movement :
    (∀ C, Robust C wager wager) ∧
    Robust (fixed people) (wager ∘ moved) (wager ∘ job) ∧
    ¬Robust (fixed people) (wager ∘ job) (wager ∘ moved) ∧
    Maximin (wager ∘ moved) (wager ∘ job) ∧ Maximin (wager ∘ job) (wager ∘ moved) := by
  have first : Worst (wager ∘ job) ann := by intro i; cases i <;> decide
  have alt : Worst (wager ∘ moved) ann := by intro i; cases i <;> decide
  rw [two_assignments _ (by decide),two_assignments _ (by decide), minima alt first, minima first alt]
  exact ⟨fun _ _ _ _ => id,by decide,by decide,by decide,by decide⟩

def upside := package 6 15

theorem tied_floor :
    Robust equalDraw upside guarantee ∧ ¬Robust equalDraw guarantee upside ∧
    Robust (fixed people) (upside ∘ job) (guarantee ∘ job) ∧
    ¬Robust (fixed people) (guarantee ∘ job) (upside ∘ job) ∧
    Robust (grouped mixed) (upside ∘ job) (guarantee ∘ job) ∧
    Robust (grouped mixed) (guarantee ∘ job) (upside ∘ job) := by
  have first : Worst (guarantee ∘ job) ann := by intro i; cases i <;> decide
  have alt : Worst (upside ∘ job) ann := by intro i; cases i <;> decide
  rw [equal_means,equal_means,fixed_prior _ (by decide),fixed_prior _ (by decide),coarse,coarse,
    minima alt first,minima first alt]
  decide

end Exchange

end Philosophy.Arguments.Maximin
end
