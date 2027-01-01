module

public import Std

/-!
# Countable conjunction and its finite approximations

John L. Bell, [Infinitary Logic, §1](https://plato.stanford.edu/entries/logic-infinitary/#1)
gives the general formation rules. We isolate a propositional fragment of
L(ω₁,ω) with countably many sentence letters. Lean's inductive type allows
well-founded trees with countably many immediate children at a conjunction.
The compactness comparison concerns ordinary finite subsets as in
[§3](https://plato.stanford.edu/entries/logic-infinitary/#3).

The examples use independent switches and a sequence of readings. No
quantifier, infinitary proof calculus or large cardinal principle is assumed.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Infinitary

inductive Formula where
  | atom (n : Nat)
  | neg (p : Formula)
  | both (p q : Formula)
  | conjoin (family : Nat → Formula)

open Formula

abbrev Valuation := Nat → Prop
abbrev Theory := Formula → Prop

def Holds (v : Valuation) : Formula → Prop
  | atom n => v n
  | neg p => ¬Holds v p
  | both p q => Holds v p ∧ Holds v q
  | conjoin f => ∀ n, Holds v (f n)

def disjoin (f : Nat → Formula) := neg (conjoin (fun n => neg (f n)))

/-- Extracting a witness from the dual definition uses classical logic. -/
theorem holds_disjoin (v : Valuation) (f : Nat → Formula) :
    Holds v (disjoin f) ↔ ∃ n, Holds v (f n) := by
  simp only [disjoin,Holds]
  exact ⟨fun h => Classical.byContradiction fun k => h (fun n hn => k ⟨n,hn⟩),
    fun ⟨n,hn⟩ h => h n hn⟩

def Models (v : Valuation) (T : Theory) := ∀ p, T p → Holds v p
def Entails (T : Theory) (p : Formula) := ∀ v, Models v T → Holds v p

theorem entails_conjoin_iff (T : Theory) (f : Nat → Formula) :
    Entails T (conjoin f) ↔ ∀ n, Entails T (f n) := by
  simp only [Entails,Holds]
  exact ⟨fun h n v hv => h v hv n,fun h v hv n => h n v hv⟩

/-! ## Every finite selection has a model -/

def allOn := conjoin atom
def switches (p : Formula) := (∃ n, p = atom n) ∨ p = neg allOn

def FinitelySatisfiable (T : Theory) :=
  ∀ xs : List Formula, (∀ p ∈ xs, T p) → ∃ v, ∀ p ∈ xs, Holds v p

/-- A bound on standalone atomic requirements in a finite selection.
The negative requirement is handled separately. -/
def cutoff : List Formula → Nat
  | [] => 0
  | atom n :: xs => max (n+1) (cutoff xs)
  | _ :: xs => cutoff xs

theorem atom_before_cutoff (xs : List Formula) {n : Nat} (h : atom n ∈ xs) :
    n < cutoff xs := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    rcases List.mem_cons.mp h with e|m
    · subst p
      simp only [cutoff]
      omega
    · have k := ih m
      cases p <;> simp only [cutoff] <;> omega

def before (k : Nat) : Valuation := fun n => n < k

theorem finite_switch_model (xs : List Formula) (hx : ∀ p ∈ xs, switches p) :
    ∀ p ∈ xs, Holds (before (cutoff xs)) p := by
  intro p h
  rcases hx p h with ⟨n,rfl⟩ | rfl
  · exact atom_before_cutoff xs h
  · simp only [Holds,allOn,before]
    exact fun on => Nat.lt_irrefl _ (on (cutoff xs))

/-- Even selections containing the denial of the whole conjunction are satisfiable. -/
theorem noncompact_switches :
    FinitelySatisfiable switches ∧ ¬∃ v, Models v switches := by
  refine ⟨fun xs h => ⟨_,finite_switch_model xs h⟩,?_⟩
  rintro ⟨v,h⟩
  have all : Holds v allOn := by
    simp only [allOn,Holds]
    exact fun n => h (atom n) (.inl ⟨n,rfl⟩)
  exact h (neg allOn) (.inr rfl) all

/-! ## Finite formulas can inspect only a bounded initial segment -/

inductive Finitary : Formula → Prop where
  | atom (n : Nat) : Finitary (.atom n)
  | neg {p : Formula} : Finitary p → Finitary (.neg p)
  | both {p q : Formula} : Finitary p → Finitary q → Finitary (.both p q)

theorem finite_support {p : Formula} (h : Finitary p) :
    ∃ k, ∀ v w : Valuation, (∀ n, n < k → (v n ↔ w n)) → (Holds v p ↔ Holds w p) := by
  induction h with
  | atom n => exact ⟨n+1,fun _ _ a => a n (Nat.lt_succ_self n)⟩
  | neg _ ih =>
    obtain ⟨k,e⟩ := ih
    exact ⟨k,fun v w a => not_congr (e v w a)⟩
  | both _ _ ih ij =>
    obtain ⟨k,e⟩ := ih
    obtain ⟨l,f⟩ := ij
    refine ⟨max k l,fun v w a => ?_⟩
    exact and_congr (e v w (fun n h => a n (by omega))) (f v w (fun n h => a n (by omega)))

/-- Changing the switch just outside a proposed support separates the formulas. -/
theorem no_finite_equivalent :
    ¬∃ p, Finitary p ∧ ∀ v, Holds v p ↔ Holds v allOn := by
  rintro ⟨p,h,same⟩
  obtain ⟨k,e⟩ := finite_support h
  let v : Valuation := fun _ => True
  let w : Valuation := fun n => n ≠ k
  have a : Holds v allOn := by simp [v,allOn,Holds]
  have b := (e v w (fun n lt => iff_of_true trivial (Nat.ne_of_lt lt))).mp ((same v).mpr a)
  have c := (same w).mp b
  simp only [allOn,Holds,w] at c
  exact c k rfl

/-! ## Changing the order of countable connectives -/

-- At least one success occurs in every tail.
def recurring := conjoin (fun n => disjoin (fun m => atom (n+m)))
-- At least one tail consists entirely of successes.
def permanent := disjoin (fun n => conjoin (fun m => atom (n+m)))

theorem recurrence (v : Valuation) :
    Holds v recurring ↔ ∀ n, ∃ j, n ≤ j ∧ v j := by
  simp only [recurring,Holds,holds_disjoin]
  constructor
  · intro h n
    obtain ⟨m,hm⟩ := h n
    exact ⟨n+m,by omega,hm⟩
  · intro h n
    obtain ⟨j,le,hj⟩ := h n
    exact ⟨j-n,by rwa [Nat.add_sub_of_le le]⟩

def alternating : Valuation := fun n => n % 2 = 0

theorem recurrence_without_permanence :
    (∀ v, Holds v permanent → Holds v recurring) ∧
    Holds alternating recurring ∧ ¬Holds alternating permanent := by
  simp only [permanent,holds_disjoin,Holds,recurrence]
  constructor
  · rintro v ⟨n,h⟩ m
    exact ⟨n+m,by omega,h m⟩
  · unfold alternating
    refine ⟨fun n => ⟨n+n,by omega,by omega⟩,?_⟩
    rintro ⟨n,h⟩
    have := h (n+1)
    omega

end Philosophy.Logic.Studies.Infinitary
