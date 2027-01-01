module

public import Philosophy.Arguments.RuleFollowing.Reconstruction

/-!
# Kripke on Wittgenstein — Rule-following

How far do the stated constraints fix the numerical continuation?
-/

@[expose] public section
namespace Philosophy.Arguments.RuleFollowing

namespace Comparison

open Reconstruction

def Pairing (s : Nat → Nat) := ∀ n, s (s n) = n+2

theorem first_forced {s : Nat → Nat} {f : Op} (rec : recursion s f)
    (two : Pairing s) : s 0 = 1 := by
  have commute (n : Nat) : s (n+2) = s n + 2 := by
    rw [← two n, two (s n)]
  have shifts (n : Nat) :
      s (2*n) = s 0 + 2*n ∧ s (2*n+1) = s 1 + 2*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, Nat.mul_succ,
          commute, commute (2*n+1)]
      omega
  have sn : s 1 ≠ 0 := by
    intro z
    have impossible := rec.2 1 1
    rw [z, rec.1] at impossible
    have o := two (f 1 1)
    rw [← impossible,z] at o
    omega
  have base := two 0
  obtain ⟨a,b⟩ := shifts (s 0 / 2)
  by_cases even : s 0 = 2 * (s 0 / 2)
  · rw [← even] at a
    omega
  have odd : 2 * (s 0 / 2)+1 = s 0 := by omega
  rw [odd] at b
  omega

def Through (s : Nat → Nat) (n : Nat) := ∀ k, k + 2 ≤ n → s (s k) = k + 2

theorem counted {s : Nat → Nat} {n : Nat} (one : s 0 = 1)
    (t : Through s n) (k : Nat) (le : k ≤ n) : generate s k = k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => exact one
    | k+2 =>
      rw [generate,generate,ih k (by omega) (by omega),t k le]

theorem interval {s : Nat → Nat} {n : Nat} {f : Op} (rec : recursion s f)
    (one : s 0 = 1) (t : Through s n) (x y : Nat) (le : x+y ≤ n) :
    f x y = x+y := by
  have run (k : Nat) : f (generate s x) (generate s k) = generate s (x+k) := by
    induction k with
    | zero => exact rec.1 _
    | succ k ih => exact (rec.2 _ _).trans (congrArg s ih)
  have h := run y
  rw [counted one t x (by omega),counted one t y (by omega), counted one t _ le] at h
  exact h

theorem full {s : Nat → Nat} {f : Op} (rec : recursion s f)
    (t : Pairing s) : f = plus := by
  funext x y
  exact interval rec (first_forced rec t) (fun k _ => t k) x y (Nat.le_refl _)

def Low (f : Op) := ∀ x y, x < 57 → y < 57 → f x y = x + y

theorem free :
    Low quus ∧ Pairing Nat.succ ∧ Nat.succ 0 = 1 ∧
    quus 68 57 ≠ 125 ∧ quus ≠ plus := by
  refine ⟨?_,fun _ => rfl,rfl,by decide,?_⟩
  · intro x y a b
    simp [quus,a,b]
  · intro h
    have e := congrFun (congrFun h 68) 57
    exact (by decide : quus 68 57 ≠ plus 68 57) e

theorem private_law (f : Op) (h : recursion Nat.succ f) : f 68 57 = 125 := by
  rw [(fixed_successor _).mp h]
  rfl

def flip (n : Nat) (h : 1 < n) := reinterpret (swap n h)

theorem double_flip (n : Nat) (h : 1 < n) (i : Nat) (lt : i < n) :
    (flip n h).step ((flip n h).step i) = (swap n h).f (i+2) := by
  simp only [flip, reinterpret, Flip.twice]
  rw [below h lt]

theorem fit (n : Nat) (h : 114 < n) :
    laws (flip n (by omega)) ∧ Low (flip n (by omega)).add ∧
    (flip n (by omega)).step 0 = 1 ∧ Through (flip n (by omega)).step (n-1) ∧
    (flip n (by omega)).add ≠ plus ∧
    (flip n (by omega)).step ((flip n (by omega)).step (n-2)) = n+1 := by
  have u : 1 < n := by omega
  refine ⟨laws_preserved _,?_,?_,?_,?_,?_⟩
  · intro x y a b
    simp only [flip,reinterpret]
    rw [below u (show x<n by omega),below u (show y<n by omega),
        below u (show x+y<n by omega)]
  · simp only [flip,reinterpret, Flip.zero]
    exact below u u
  · intro k e
    rw [double_flip n u _ (by omega),below u (show k+2<n by omega)]
  · intro e
    have d := changed u
    change (flip n u).add _ _ = _ at d
    rw [e] at d
    unfold plus at d
    omega
  · rw [double_flip n u _ (by omega),Nat.sub_add_cancel (by omega : 2 ≤ n)]
    simp [swap,exchange]

theorem gap :
    laws (flip 125 (by decide)) ∧ Low (flip 125 (by decide)).add ∧
    (flip 125 (by decide)).add 68 57 ≠ 125 := by
  have h := fit 125 (by decide)
  exact ⟨h.1,h.2.1,by decide⟩

theorem enough {a : Arithmetic} (r : recursion a.step a.add)
    (one : a.step 0 = 1) (t : Through a.step 125) : a.add 68 57 = 125 :=
  interval r one t 68 57 (by decide)

theorem beyond :
    ∃ a, laws a ∧ Low a.add ∧ a.step 0 = 1 ∧ Through a.step 125 ∧
      a.add 68 57 = 125 ∧ a.add ≠ plus := by
  obtain ⟨l,u,b,t,h,_⟩ := fit 126 (by decide)
  exact ⟨_,l,u,b,t,enough l.1 b t,h⟩

theorem pupil :
    ∃ a, laws a ∧ Low a.add ∧ a.step 0 = 1 ∧ Through a.step 1001 ∧
      a.step (a.step 1000) ≠ 1002 := by
  obtain ⟨l,u,b,t,_,d⟩ := fit 1002 (by decide)
  exact ⟨_,l,u,b,t,by rw [show 1000 = 1002-2 by decide,d]; decide⟩

theorem lesson (s : Nat → Nat) (t : Through s 1002) :
    s (s 1000) = 1002 := t 1000 (by decide)

theorem partial_lesson :
    ∃ a, laws a ∧ Low a.add ∧ a.step 0 = 1 ∧ Through a.step 1002 ∧
      a.step (a.step 1000) = 1002 ∧ ¬ Pairing a.step := by
  obtain ⟨l,u,b,t,_,d⟩ := fit 1003 (by decide)
  refine ⟨_,l,u,b,t,lesson _ t,?_⟩
  intro h
  rw [h] at d
  contradiction

theorem ordinary :
    laws standard ∧ Low standard.add ∧ standard.step 0 = 1 ∧
    Pairing standard.step ∧ (∀ n, Through standard.step n) ∧
    standard.add 68 57 = 125 := by
  refine ⟨⟨(fixed_successor _).mpr rfl,?_,?_,?_,Nat.add_comm,?_⟩,
    fun _ _ _ _ => rfl,rfl,fun _ => rfl,fun _ _ _ => rfl,rfl⟩
  · intro x
    refine ⟨x,?_⟩
    induction x <;> simp_all [generate,standard]
  · exact fun _ _ => Nat.succ.inj
  · exact Nat.succ_ne_zero
  · exact fun x y z => (Nat.add_assoc x y z).symm

def oddSwitch (n : Nat) := if n = 125 then 127 else if n = 127 then 125 else n

def oddLabels : Flip := ⟨oddSwitch,by
  intro n
  unfold oddSwitch
  split <;> split <;> simp_all <;> omega, rfl⟩

theorem even_lesson :
    let a := reinterpret oddLabels
    laws a ∧ Low a.add ∧ a.step 0 = 1 ∧
      (∀ n, a.step (a.step (2*n)) = 2*n+2) ∧
      a.step (a.step 1000) = 1002 ∧ a.add 68 57 = 127 := by
  refine ⟨laws_preserved _,?_,rfl,?_,by decide,by decide⟩
  · intro x y hx hy
    simp only [reinterpret,oddLabels,oddSwitch]
    grind
  · intro n
    have ev (m : Nat) : oddLabels.f (2*m) = 2*m := by
      simp only [oddLabels,oddSwitch]
      grind
    simp only [reinterpret,Flip.twice,ev]
    exact ev (n+1)

end Comparison

end Philosophy.Arguments.RuleFollowing
end
