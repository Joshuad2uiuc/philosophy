module

public import Philosophy.Arguments.Ravens.Reconstruction

/-!
# Hempel — The ravens paradox

Does the report positively confirm that all ravens in the sampled population are black?
-/

@[expose] public section
namespace Philosophy.Arguments.Ravens

namespace Comparison

open Reconstruction
inductive Item | bird | pale | leaf | shoe deriving DecidableEq
open Item
def raven (x : Item) := x = bird ∨ x = pale
def black (x : Item) := x = bird ∨ x = shoe
def pass (x : Item) := x ≠ pale
def single (x : Item) (y : Item) := y = x
def good (r : Item → Prop) := ∀ x, r x → conforms raven black x
theorem descriptions (x : Item) :
    (conforms raven black x ↔ pass x) ∧ (conforms (fun y => ¬black y)
      (fun y => ¬raven y) x ↔ pass x) := by
  cases x <;> simp [conforms,raven,black,pass]
theorem local_meaning (c : Test Item) (ok : Positive c ∧ Equivalent c ∧ NoViolation c)
    (r : Item → Prop) :
    (∀ x, r x → c raven black x) ↔ ∀ x, r x → pass x := by
  rw [(unique_local_test _).mp ok]
  simp only [(descriptions _).1]

structure Pool where
  r : Nat
  v : Nat
  l : Nat
  s : Nat
inductive Draw | birds | light | any | picked deriving DecidableEq
open Draw
def eligible (d : Draw) (x : Item) : Prop :=
  match d with
  | birds => raven x
  | light => ¬black x
  | any => True
  | picked => x = leaf

open Classical in
noncomputable def mass (u : Pool) (d : Draw) (r : Item → Prop) :=
  let a := fun x n => if eligible d x ∧ r x then n else 0
  a bird u.r + a pale u.v + a leaf u.l + a shoe u.s
noncomputable def size (u : Pool) (d : Draw) := mass u d (fun _ => True)
def usable (t f : Pool) (d : Draw) (r : Item → Prop) :=
  t.v = 0 ∧ 0 < f.v ∧ 0 < size t d ∧ 0 < size f d ∧
    0 < mass t d r + mass f d r
def favors (t f : Pool) (d : Draw) (r : Item → Prop) :=
  mass f d r * size t d < mass t d r * size f d
inductive Rule | instanceTest | design | update
open Rule
def evidence (v : Rule) (t f : Pool) (d : Draw) (r : Item → Prop) :=
  match v with
  | instanceTest => good r
  | design => d ≠ picked ∧ good r
  | update => favors t f d r

theorem critical (t f : Pool) (d : Draw) (r : Item → Prop) :
    favors t f d r ↔
    mass t d r * size f d + mass f d r * size t d < 2*(mass t d r * size f d) := by
  unfold favors; omega
theorem diagnostic (t f : Pool) (h : t.v = 0) (bad : 0 < f.v) (l : 0 < t.l) :
    favors t f light (single leaf) ∧ favors t f any pass ∧
    ¬favors t f picked (single leaf) := by
  simp [favors,mass,size,eligible,black,pass,single,h]
  have a := Nat.mul_pos l bad
  have b := Nat.mul_pos bad (show 0 < t.r+t.l+t.s by omega)
  grind

def T : Pool := ⟨2,0,1,3⟩
def F : Pool := ⟨1,1,3,1⟩
def noT : Pool := ⟨2,0,0,4⟩
def noF : Pool := ⟨1,1,0,4⟩

theorem fit :
    usable T F birds (single bird) ∧ usable T F light (single leaf) ∧
    usable T F any (single leaf) ∧ usable T F any pass ∧
    usable T F picked (single leaf) ∧ usable T F any (single shoe) ∧
    usable noT F any (single leaf) ∧ usable T noF any (single leaf) ∧
    ¬usable noT F light (single leaf) := by
  simp [usable,size,mass,eligible,raven,black,single,pass,T,F,noT,noF]

theorem conforming (r : Item → Prop) : good r ↔ ∀ x, r x → pass x := by
  simp only [good,(descriptions _).1]
theorem basic (v : Rule) :
    evidence v T F birds (single bird) ∧ evidence v T F light (single leaf) ∧
    evidence v T F any pass ∧ evidence v T F any (single shoe) := by
  cases v <;> simp [evidence,conforming,single,favors,pass,eligible,raven,black,T,F,mass,size]
theorem shift (v : Rule) :
    (evidence v T F any (single leaf) ↔ v ≠ update) ∧
    (evidence v T F picked (single leaf) ↔ v = instanceTest) ∧
    favors F T any (single leaf) := by
  cases v <;> simp [evidence,conforming,single,favors,pass,eligible,T,F,mass,size]
theorem decisive (v : Rule) :
    (evidence v noT F any (single leaf) ↔ v ≠ update) ∧
    evidence v T noF any (single leaf) ∧
    mass noT any (single leaf) = 0 ∧ mass noF any (single leaf) = 0 := by
  cases v <;> simp [evidence,conforming,single,favors,pass,eligible,T,F,noT,noF,mass,size]

def waiting (t : Pool) (k : Nat) := (t.r + t.s)^k*t.l
theorem timing (k : Nat) :
    (waiting F k < waiting T k ↔ 2 ≤ k) ∧
    (waiting T k < waiting F k ↔ k < 2) := by
  have h : ∀ n, waiting F (n+2) < waiting T (n+2) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      unfold waiting F T at *
      rw [show n+1+2=n+2+1 by omega,Nat.pow_succ _ (n+2),Nat.pow_succ _ (n+2)]
      simp at *
      omega
  match k with
  | 0 => decide
  | 1 => decide
  | n+2 => have := h n; omega
theorem ratio (t : Pool) (k : Nat) :
    waiting t k * size t light =
       mass t light (single leaf) * ((t.r+t.s)^k * (t.v+t.l)) := by
  simp [waiting,size,mass,eligible,black,single]
  grind

end Comparison

end Philosophy.Arguments.Ravens
end
