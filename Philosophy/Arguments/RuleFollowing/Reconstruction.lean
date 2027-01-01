module

public import Std

/-!
# Kripke on Wittgenstein — Rule-following

What fixes the answer to a new sum if past examples leave several rules open?
-/

@[expose] public section
namespace Philosophy.Arguments.RuleFollowing

namespace Reconstruction

abbrev Op := Nat → Nat → Nat
def plus (x y : Nat) := x + y
def quus (x y : Nat) := if x < 57 ∧ y < 57 then x + y else 5
def agrees (f g : Op) (past : List (Nat × Nat)) : Prop :=
  ∀ xy ∈ past, f xy.1 xy.2 = g xy.1 xy.2

theorem quus_iff (past : List (Nat × Nat)) :
    agrees plus quus past ↔ ∀ xy ∈ past, xy.1 < 57 ∧ xy.2 < 57 := by
  unfold agrees plus quus
  constructor
  · intro h xy mem
    have eq := h xy mem
    split at eq
    · assumption
    · omega
  · intro h xy mem
    exact (ite_eq_left (h xy mem)).symm

theorem kripke : plus 68 57 = 125 ∧ quus 68 57 = 5 ∧ quus 57 0 ≠ 57 := by
  decide

-- Once the base and successor are given their ordinary interpretation,
-- the recursive specification determines every answer.
def recursion (step : Nat → Nat) (op : Op) : Prop :=
  (∀ x, op x 0 = x) ∧ ∀ x y, op x (step y) = step (op x y)

theorem fixed_successor (op : Op) : recursion Nat.succ op ↔ op = plus := by
  constructor
  · rintro ⟨zero,next⟩
    funext x y
    induction y with
    | zero => exact zero x
    | succ y ih => rw [next, ih]; rfl
  · rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩

-- Rival interpretation of the whole pair of operation signs, fixing zero.
structure Arithmetic where
  step : Nat → Nat
  add : Op

def standard : Arithmetic := ⟨Nat.succ,plus⟩
def generate (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => s (generate s n)
def laws (a : Arithmetic) : Prop :=
  recursion a.step a.add ∧ (∀ x, ∃ n, generate a.step n = x) ∧
  (∀ x y, a.step x = a.step y → x = y) ∧ (∀ x, a.step x ≠ 0) ∧
  (∀ x y, a.add x y = a.add y x) ∧
  (∀ x y z, a.add x (a.add y z) = a.add (a.add x y) z)

theorem unique_given_step {a b : Arithmetic} (la : laws a) (lb : laws b)
    (same : a.step = b.step) : a.add = b.add := by
  funext x y
  obtain ⟨n,rfl⟩ := la.2.1 y
  induction n with
  | zero => exact (la.1.1 x).trans (lb.1.1 x).symm
  | succ n ih =>
    rw [generate,la.1.2,ih]
    exact (congrArg (fun f : Nat → Nat => f (b.add x (generate a.step n))) same).trans
      ((lb.1.2 x _).symm.trans
        (congrArg (fun f : Nat → Nat => b.add x (f (generate a.step n))) same.symm))

structure Flip where
  f : Nat → Nat
  twice : ∀ n, f (f n) = n
  zero : f 0 = 0

def reinterpret (p : Flip) : Arithmetic where
  step x := p.f (p.f x + 1)
  add x y := p.f (p.f x + p.f y)

theorem cancel_flip (p : Flip) {x y : Nat} (eq : p.f x = p.f y) : x = y := by
  simpa only [p.twice] using congrArg p.f eq

theorem generates (p : Flip) (n : Nat) :
    generate (reinterpret p).step n = p.f n := by
  induction n with
  | zero => exact p.zero.symm
  | succ n ih =>
    rw [generate,ih]
    simp only [reinterpret,p.twice]

theorem laws_preserved (p : Flip) : laws (reinterpret p) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [reinterpret,p.zero,Nat.add_zero,p.twice]
  · intro x y
    simp only [reinterpret,p.twice,Nat.add_assoc]
  · intro x
    exact ⟨p.f x,(generates p _).trans (p.twice x)⟩
  · intro x y e
    exact cancel_flip p (Nat.succ.inj (cancel_flip p e))
  · intro x e
    exact Nat.succ_ne_zero _ (cancel_flip p (e.trans p.zero.symm))
  · intro x y
    simp only [reinterpret,Nat.add_comm]
  · intro x y z
    simp only [reinterpret,p.twice,Nat.add_assoc]

def exchange (k n : Nat) := if n = k then k+1 else if n = k+1 then k else n

theorem exchange_twice (k n : Nat) : exchange k (exchange k n) = n := by
  unfold exchange
  split <;> split <;> simp_all <;> omega

def swap (k : Nat) (h : 1 < k) : Flip :=
  ⟨exchange k,exchange_twice k,by simp [exchange,Nat.ne_of_lt (Nat.lt_trans Nat.zero_lt_one h)]⟩

theorem below {k n : Nat} (h : 1 < k) (lt : n < k) : (swap k h).f n = n := by
  simp [swap,exchange,Nat.ne_of_lt lt,Nat.ne_of_lt (Nat.lt_succ_of_lt lt)]

theorem changed {k : Nat} (h : 1 < k) :
    (reinterpret (swap k h)).add (k-1) 1 = k+1 := by
  change (swap k h).f ((swap k h).f (k-1) + (swap k h).f 1) = _
  rw [below h (show k-1 < k by omega),below h h,show k-1+1 = k by omega]
  simp [swap,exchange]

theorem third_answer : (reinterpret (swap 125 (by decide))).add 68 57 = 126 := by
  decide

-- A test can choose the next query after hearing the answer. Every run terminates.
inductive Query where
  | sum (x y : Nat)
  | successor (x : Nat)
def reply (a : Arithmetic) : Query → Nat
  | .sum x y => a.add x y
  | .successor x => a.step x
inductive Test where
  | finish (verdict : Bool)
  | ask (q : Query) (more : Nat → Test)
def run (a : Arithmetic) : Test → List (Query × Nat) × Bool
  | .finish v => ([],v)
  | .ask q more =>
    let n := reply a q
    let rest := run a (more n)
    ((q,n) :: rest.1,rest.2)
def ceiling : Test → Nat
  | .finish _ => 1
  | .ask q more =>
    let n := reply standard q
    max n (ceiling (more n))

theorem short_reply {k : Nat} (h : 1 < k) (q : Query) (small : reply standard q < k) :
    reply (reinterpret (swap k h)) q = reply standard q := by
  cases q with
  | sum x y =>
    change x + y < k at small
    change (swap k h).f ((swap k h).f x + (swap k h).f y) = x + y
    rw [below h (show x < k by omega),below h (show y < k by omega),below h small]
  | successor x =>
    change x + 1 < k at small
    change (swap k h).f ((swap k h).f x + 1) = x + 1
    rw [below h (show x < k by omega), below h small]

theorem three_way (past : List (Nat × Nat))
    (small : ∀ xy ∈ past, xy.1 < 57 ∧ xy.2 < 57) :
    ∃ a : Arithmetic, laws a ∧ agrees plus quus past ∧ agrees plus a.add past ∧
      plus 68 57 = 125 ∧ quus 68 57 = 5 ∧ a.add 68 57 = 126 := by
  refine ⟨reinterpret (swap 125 (by decide)),laws_preserved _,(quus_iff past).mpr small,
    ?_,kripke.1,kripke.2.1,third_answer⟩
  intro xy mem
  obtain ⟨l,r⟩ := small xy mem
  exact (short_reply (k := 125) (by decide) (.sum xy.1 xy.2)
    (show xy.1 + xy.2 < 125 by omega)).symm

theorem same_run {k : Nat} (h : 1 < k) (t : Test) (above : ceiling t < k) :
    run (reinterpret (swap k h)) t = run standard t := by
  induction t with
  | finish => rfl
  | ask q more ih =>
    rw [ceiling] at above
    have small := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) above
    have rest := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) above
    simp only [run,short_reply h q small,ih _ rest]

theorem indistinguishable (t : Test) (limit : Nat) :
    ∃ a : Arithmetic, laws a ∧ run a t = run standard t ∧
      ∃ x, limit < x ∧ a.add x 1 ≠ plus x 1 := by
  let k := ceiling t + limit + 3
  have big : 1 < k := by unfold k; omega
  refine ⟨reinterpret (swap k big),laws_preserved _,same_run big t ?_,k-1,?_,?_⟩
  · unfold k; omega
  · unfold k; omega
  · rw [changed]
    unfold plus
    omega

theorem no_recognizer :
    ¬ ∃ t : Test, ∀ a : Arithmetic, laws a → ((run a t).2 = true ↔ a.add = plus) := by
  rintro ⟨t,valid⟩
  have ordinary : laws standard := by
    have e : reinterpret ⟨id,fun _ => rfl,rfl⟩ = standard := rfl
    exact e ▸ laws_preserved _
  obtain ⟨a,h,same,x,_,diff⟩ := indistinguishable t 0
  have answer := (valid standard ordinary).mpr rfl
  rw [← same] at answer
  exact diff (congrFun (congrFun ((valid a h).mp answer) x) 1)

end Reconstruction

end Philosophy.Arguments.RuleFollowing
end
