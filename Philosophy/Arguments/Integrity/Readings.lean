module

public import Philosophy.Arguments.Integrity.Reconstruction

/-!
# Williams — Integrity and negative responsibility

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Integrity

/-!
## Alternative premises

What survives if Pedro’s promise depends on Jim’s choice of victim?
-/

namespace Alternatives
open Reconstruction Reconstruction.Decision
variable {P : Type}
def result (deaths : P → Nat) (refusal : Nat) : Decision P → Record
  | decline => ⟨false, refusal⟩
  | accept v => ⟨true, deaths v⟩

def best (d : P → Nat) (n k : Nat) (a : Decision P) :=
  ∀ b, charged k (result d n a) ≤ charged k (result d n b)

theorem threshold (d : P → Nat) (n k : Nat) (v : P) (low : ∀ u, d v ≤ d u) :
    best d n k decline ↔ n ≤ d v + k := by
  constructor
  · intro h
    simpa [charged,result] using h (accept v)
  · intro h b
    cases b with
    | decline => exact Nat.le_refl _
    | accept u =>
      have g := low u
      simp [charged,result]
      omega

def varied (v : Fin 20) := if v = 0 then 1 else 20

theorem reneges :
    (∀ k, best varied 20 k decline ↔ 19 ≤ k) ∧
    best varied 20 0 (accept 0) ∧ ¬best varied 20 0 (accept 1) := by
  have low : ∀ v, varied 0 ≤ varied v := by intro v; simp [varied]; split <;> decide
  refine ⟨fun k => (threshold _ _ _ _ low).trans ?_, ?_, ?_⟩
  · simp [varied]
    omega
  · intro b
    cases b with
    | decline => decide
    | accept v => exact low v
  · exact fun h => (by decide : ¬ charged 0 (result varied 20 (accept 1)) ≤
        charged 0 (result varied 20 (accept 0))) (h (accept 0))

def fewer (x y : Record) :=
  x.deaths < y.deaths ∨ (x.deaths = y.deaths ∧ x.breach = false ∧ y.breach = true)
def twice (x : Record) := 2*x.deaths + if x.breach then 1 else 0

theorem scale (x y : Record) : fewer x y ↔ twice x < twice y := by
  rcases x with ⟨b,n⟩
  rcases y with ⟨c,m⟩
  cases b <;> cases c <;> simp [fewer,twice] <;> omega

theorem discriminate :
    fewer ⟨true,1⟩ ⟨false,20⟩ ∧ Priority ⟨false,20⟩ ⟨true,1⟩ ∧
    fewer ⟨false,20⟩ ⟨true,20⟩ ∧
    charged 0 ⟨false,20⟩ = charged 0 ⟨true,20⟩ ∧
    ¬∃ k, ∀ x y, fewer x y ↔ charged k x < charged k y := by
  refine ⟨Or.inl (by decide),counter_ranking.1,Or.inr ⟨rfl,rfl,rfl⟩,rfl,?_⟩
  rintro ⟨k,h⟩
  have pos := (h ⟨false,20⟩ ⟨true,20⟩).mp (Or.inr ⟨rfl,rfl,rfl⟩)
  have small := (h ⟨true,19⟩ ⟨false,20⟩).mp (Or.inl (by decide))
  simp [charged] at pos small
  omega
end Alternatives

/-!
## Boundary case

When Jim expects to save more lives, does each prisoner have better prospects?
-/

namespace Boundary
open Reconstruction
abbrev Person := Fin 20
abbrev Counts := Person → Nat
def good (count : Counts) := ((List.finRange 20).map count).sum
def saved (count : Counts) (i : Person) :=
  ((List.finRange 20).map (fun j => if j = i then 0 else count j)).sum
def totals (count : Counts) (bluff : Nat) := 20 * bluff < 19 * good count
def each (count : Counts) (bluff : Nat) := ∀ i, bluff < saved count i

theorem accounting_aux (l : List Person) (nodup : l.Nodup) (count : Counts) (i : Person) :
    (l.map count).sum =
      (if i ∈ l then count i else 0) + (l.map (fun j => if j = i then 0 else count j)).sum := by
  induction l with
  | nil => simp
  | cons j t ih =>
    obtain ⟨out,unique⟩ := List.nodup_cons.mp nodup
    specialize ih unique
    by_cases equal : j = i
    · subst j
      simp [out] at ih
      simp [ih]
    · simp [equal, Ne.symm equal]
      omega

theorem accounting (count : Counts) (i : Person) :
    good count = count i + saved count i := by
  have h := accounting_aux (List.finRange 20) (List.nodup_finRange 20) count i
  simpa [good,saved] using h

theorem test (count : Counts) (bluff : Nat) :
    each count bluff ↔ ∀ i, bluff + count i < good count := by
  unfold each
  apply forall_congr'
  intro i
  have h := accounting count i
  omega

def equal (k : Nat) : Counts := fun _ => k
theorem fair (k b : Nat) : each (equal k) b ↔ totals (equal k) b := by
  have sum : good (equal k) = 20*k := by
    have total (l : List Person) : (l.map (equal k)).sum = l.length * k := by
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih,equal,Nat.add_mul,Nat.add_comm]
    simpa [good] using total (List.finRange 20)
  rw [test]
  unfold totals
  rw [sum]
  constructor
  · intro h
    have hx := h 0
    unfold equal at hx
    omega
  · intro h i
    unfold equal
    omega
def concentrated (m : Nat) : Counts := fun i => if i = 0 then m else 0

theorem burden (m : Nat) :
    good (concentrated m) = m ∧ saved (concentrated m) 0 = 0 := by
  have z : saved (concentrated m) 0 = 0 := by
    unfold saved
    have e : (fun j : Person => if j = 0 then 0 else concentrated m j) = (fun _ => 0) := by
      funext j
      by_cases h : j = 0 <;> simp [h,concentrated]
    rw [e]
    decide
  rw [accounting _ 0,z]
  simp [concentrated]
-- 40 joint tickets per selected person. Pedro relents in one per person.
-- First schedule honors on two per person, second on all 40 draws of 0 alone.
theorem same_forecast :
    good (equal 2) = good (concentrated 40) ∧
    totals (equal 2) 20 ∧ totals (concentrated 40) 20 ∧
    each (equal 2) 20 ∧ ¬ each (concentrated 40) 20 ∧
    saved (concentrated 40) 0 < 20 := by
  have a : good (equal 2) = 40 := by decide
  have b := (burden 40).1
  have c := (burden 40).2
  have yes : totals (equal 2) 20 := by unfold totals; omega
  exact ⟨a.trans b.symm,yes,by unfold totals; omega,
    (fair ..).mpr yes,fun h => by have := h 0; omega,by omega⟩

open Plan Decision
theorem original :
    (∀ i : Person, Optimal proceed (fun _ => 0) (accept i) ∧
      Death proceed decline i ∧ Death proceed (accept i) i ∧ ¬ Death relent decline i) ∧
    totals (concentrated 20) 0 ∧ ¬ each (concentrated 20) 0 ∧ each (equal 1) 0 ∧
    (∀ cost : Nat, Optimal proceed (fun _ : Person => cost) decline ↔ 19 ≤ cost) := by
  refine ⟨fun i => ⟨jim.1 i,Or.inr ⟨rfl,rfl⟩,(survivor ..).mpr rfl,?_⟩,
    by unfold totals; decide,?_, (fair ..).mpr (by unfold totals; decide),jim.2.2⟩
  · rintro (h|⟨_,h⟩) <;> cases h
  · intro h
    have := h 0
    have eq := (burden 20).2
    omega
theorem total_saved (f : Counts) : good (saved f) = 19 * good f := by
  have sum (l : List Person) :
      (l.map (saved f)).sum + (l.map f).sum = l.length * good f := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.add_mul]
      have eq := accounting f j
      omega
  have t := sum (List.finRange 20)
  rw [List.length_finRange] at t
  change good (saved f) + good f = 20 * good f at t
  omega
end Boundary

/-!
## Related arguments

Do Jim and Pedro have the same power to prevent twenty deaths, and does that settle what each
person does?
-/

namespace Exchange
open Reconstruction

open Decision Plan
abbrev Person := Fin 20
abbrev Move := Decision Person
structure Policy where
  threat : Plan
  frees : Person → Bool

def lost (p : Policy) : Move → Nat
  | decline => if p.threat = proceed then 20 else 0
  | accept v => if p.frees v then 1 else 20
def offer (q : Plan) : Policy := ⟨q,fun _ => true⟩
def kept (p : Policy) := ∀ v, p.frees v = true
def Among (C : Policy → Prop) (k : Nat) :=
  ∃ a, ∀ p, C p → lost p a ≤ k
def Command (C : Policy → Prop) (k : Nat) :=
  ∃ p, C p ∧ ∀ a, lost p a ≤ k
def After (C : Policy → Prop) (k : Nat) :=
  ∀ p, C p → ∃ a, lost p a ≤ k

theorem standing (q : Plan) (a : Move) :
    lost (offer q) a = loss q (fun _ => 0) a := by
  cases a <;> cases q <;> rfl

theorem pivotal (v : Person) :
    lost (offer proceed) decline = 20 ∧
    lost (offer proceed) (accept v) = 1 ∧ lost (offer relent) decline = 0 ∧
    (∀ p : Person, ByPedro proceed decline p ∧ ¬ ByJim decline p ∧
      ¬ (∀ q, ByPedro q decline p)) ∧
    (∀ p, Death proceed (accept v) p ↔ v = p) ∧
    Optimal proceed (fun _ => 0) (accept v) ∧
    ¬ Optimal relent (fun _ => 0) (accept v) := by
  refine ⟨rfl,rfl,rfl,fun p => ⟨(authorship v p).1,(authorship v p).2.2⟩,
    survivor _ _,jim.1 _,?_⟩
  rw [plan_matters]
  intro h
  cases h

theorem powers (C : Policy → Prop) (actual : C (offer proceed)) :
    (Among C 1 ↔ ∃ v, ∀ p, C p → p.frees v = true) ∧
    (Command C 1 ↔ C (offer relent)) ∧
    ¬Among C 0 ∧ ¬Command C 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    · rintro ⟨a,h⟩
      cases a with
      | decline => exact ((by decide : ¬ 20 ≤ 1) (h _ actual)).elim
      | accept v =>
        refine ⟨v,fun p hp => ?_⟩
        have g := h p hp
        change (if p.frees v then 1 else 20) ≤ 1 at g
        split at g <;> first | assumption | omega
    · rintro ⟨v,h⟩
      exact ⟨accept v,fun p hp => by simp [lost,h p hp]⟩
  · constructor
    · rintro ⟨⟨q,f⟩,ok,h⟩
      have all : ∀ v, f v = true := by
        intro v
        have j := h (accept v)
        change (if f v then 1 else 20) ≤ 1 at j
        split at j <;> first | assumption | omega
      have eq := funext all
      cases q with
      | proceed => exact ((by decide : ¬20 ≤ 1) (h decline)).elim
      | relent => rw [eq] at ok; exact ok
    · intro e
      exact ⟨_,e,fun a => by cases a <;> simp [lost,offer]⟩
  · rintro ⟨a,h⟩
    have g := h _ actual
    cases a <;> simp [lost,offer] at g
  · rintro ⟨p,_,h⟩
    have g := h (accept 0)
    change (if p.frees 0 then 1 else 20) ≤ 0 at g
    split at g <;> omega

def limited (p : Policy) := ∃ v, p.frees v = true
def spareOnly (u : Person) : Policy := ⟨proceed,fun v => decide (u = v)⟩

theorem promises :
    Among kept 1 ∧ Command kept 1 ∧
    After limited 1 ∧ ¬Among limited 1 ∧ Command limited 1 ∧
    ¬ After (fun _ => True) 1 := by
  have a := powers kept (fun _ => rfl)
  have b := powers limited ⟨0,rfl⟩
  refine ⟨a.1.mpr ⟨0,fun _ p => p _⟩,a.2.1.mpr (fun _ => rfl),?_,?_,
    b.2.1.mpr ⟨0,rfl⟩,?_⟩
  · rintro p ⟨u,h⟩
    exact ⟨accept u,by simp [lost,h]⟩
  · rw [b.1]
    rintro ⟨v,h⟩
    have force : ∀ u, u = v := by
      intro u
      exact of_decide_eq_true (h (spareOnly u) ⟨u,by simp [spareOnly]⟩)
    exact (by decide : (0 : Person) ≠ 1) ((force 0).trans (force 1).symm)
  · intro h
    obtain ⟨a,g⟩ := h ⟨proceed,fun _ => false⟩ True.intro
    cases a <;> simp [lost] at g

theorem cooperative :
    (∀ a, (∃ p, kept p ∧ lost p a = 0) ↔ a = decline) ∧
    ¬Among kept 0 ∧ ¬Command kept 0 ∧
    (∃ p a, kept p ∧ lost p a = 0) := by
  refine ⟨?_,(powers kept (fun _ => rfl)).2.2.1,
    (powers kept (fun _ => rfl)).2.2.2,offer relent,decline,fun _ => rfl,rfl⟩
  intro a
  constructor
  · rintro ⟨p,h,g⟩
    cases a with
    | decline => rfl
    | accept v => simp [lost,h v] at g
  · rintro rfl
    exact ⟨offer relent,fun _ => rfl,rfl⟩

def cleanJim (a : Move) := ∀ x, ¬ByJim a x
-- ByPedro applies on policies that keep the release term.
def cleanPedro (q : Plan) (a : Move) := ∀ x, ¬ByPedro q a x

theorem deeds (q : Plan) (a : Move) :
    (cleanJim a ↔ a = decline) ∧
    (cleanPedro q a ↔ lost (offer q) a ≤ 1) ∧
    (cleanJim a ∧ cleanPedro q a ↔ lost (offer q) a = 0) := by
  cases a <;> cases q <;> simp [cleanJim,cleanPedro,ByPedro,ByJim,lost,offer]
  all_goals exact ⟨0⟩

theorem asymmetry :
    (∃ a, ∀ q, cleanJim a ∧ lost (offer q) a ≤ 20) ∧
    ¬ (∃ a, ∀ q, cleanJim a ∧ lost (offer q) a ≤ 1) ∧
    (∃ q, ∀ a, cleanPedro q a ∧ lost (offer q) a ≤ 1) ∧
    ¬ (∃ q, ∀ a, cleanJim a ∧ lost (offer q) a ≤ 1) := by
  refine ⟨⟨decline,fun q => ⟨(deeds q _).1.mpr rfl,by cases q <;> decide⟩⟩,
    ?_,⟨relent,fun a => ?_⟩,?_⟩
  · rintro ⟨a,h⟩
    have k := (deeds proceed a).1.mp (h proceed).1
    subst a
    exact (by decide : ¬20 ≤ 1) (h proceed).2
  · have k : lost (offer relent) a ≤ 1 := by cases a <;> simp [lost,offer]
    exact ⟨(deeds _ _).2.1.mpr k,k⟩
  · rintro ⟨q,h⟩
    have e := (deeds q (accept 0)).1.mp (h (accept 0)).1
    cases e

def better (p : Policy) (a b : Move) :=
  lost p a < lost p b ∨
    (lost p a = lost p b ∧ cleanJim a ∧ ¬ cleanJim b)

theorem same_choice (p : Policy) :
    (∀ a b, better p a b ↔ lost p a < lost p b) ↔
      (p.threat = proceed → kept p) := by
  constructor
  · intro h t v
    cases g : p.frees v
    · have eq : lost p decline = lost p (accept v) := by simp [lost,t,g]
      have j := (h decline (accept v)).mp (.inr ⟨eq,(deeds proceed _).1.mpr rfl,
        fun k => by cases (deeds proceed _).1.mp k⟩)
      exact (Nat.lt_irrefl _) (eq ▸ j : lost p (accept v) < lost p (accept v)) |>.elim
    · rfl
  · intro h a b
    refine ⟨?_,Or.inl⟩
    rintro (l|⟨e,f,g⟩)
    · exact l
    have d := (deeds proceed _).1.mp f
    subst a
    cases b with
    | decline => exact (g f).elim
    | accept v =>
      cases q : p.threat
      · simp [lost,q,h q v] at e
      · simp [lost,q] at e
        split at e <;> omega

def preferred (rule : Move → Move → Prop) (a : Move) := ∀ b, ¬rule b a
def fewer (p : Policy) (a b : Move) := lost p a < lost p b

theorem same_best (p : Policy) :
    (∀ a, preferred (better p) a ↔ preferred (fewer p) a) ↔
    (p.threat = proceed → limited p) := by
  constructor
  · intro h t
    apply Classical.byContradiction
    intro none
    have all : ∀ a, lost p a = 20 := by
      intro a
      cases a with
      | decline => simp [lost,t]
      | accept v =>
        have m : p.frees v ≠ true := fun e => none ⟨v,e⟩
        simp [lost,m]
    have k := (h (accept 0)).mpr (fun b => by simp [fewer,all])
    apply k decline
    exact .inr ⟨by rw [all,all],(deeds proceed _).1.mpr rfl,
      fun g => by cases (deeds proceed _).1.mp g⟩
  · intro h a
    refine ⟨fun k b z => k b (.inl z),?_⟩
    intro best b k
    rcases k with l | ⟨e,g,w⟩
    · exact best _ l
    have d := (deeds proceed _).1.mp g
    subst b
    cases q : p.threat
    · obtain ⟨v,r⟩ := h q
      apply best (accept v)
      unfold fewer
      rw [← e]
      simp [lost,q,r]
    · cases a with
      | decline => exact w g
      | accept v =>
        simp [lost,q] at e
        split at e <;> omega

theorem diagnostic :
    (∀ a, preferred (better (spareOnly 0)) a ↔ preferred (fewer (spareOnly 0)) a) ∧
    better (spareOnly 0) decline (accept 1) ∧
    ¬ fewer (spareOnly 0) decline (accept 1) ∧
    preferred (better (spareOnly 0)) (accept 0) ∧
    ¬ preferred (better ⟨proceed,fun _ => false⟩) (accept 0) ∧
    preferred (fewer ⟨proceed,fun _ => false⟩) (accept 0) := by
  have h := (same_best (spareOnly 0)).mpr (fun _ => ⟨0,rfl⟩)
  refine ⟨h,.inr ⟨rfl,(deeds proceed _).1.mpr rfl,
    fun g => by cases (deeds proceed _).1.mp g⟩,Nat.lt_irrefl 20,(h _).mpr ?_,?_,?_⟩
  · intro b
    cases b <;> simp [fewer,lost,spareOnly]
    split <;> omega
  · intro w
    exact w decline (.inr ⟨rfl,(deeds proceed _).1.mpr rfl,
      fun g => by cases (deeds proceed _).1.mp g⟩)
  · intro b
    cases b <;> simp [fewer,lost]
end Exchange

end Philosophy.Arguments.Integrity
end
