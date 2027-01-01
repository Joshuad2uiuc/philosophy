module

public import Std

/-!
# Two uses of higher types

These are shallow reconstructions. Lean supplies functions, application
and abstraction. We do not implement either theory's syntax or derive its
metatheory.

* Christoph Benzmüller and Peter Andrews, SEP, “Church’s Type Theory”,
  §1.2.2, example 3, and §2. The proof of THM15B uses the commutation
  observation reported by Peter B. Andrews in *Proving Theorems of Type
  Theory Automatically with TPS* (2005). The pointwise comparison is ours.
* Peter Dybjer and Erik Palmgren, SEP, “Intuitionistic Type Theory”, §§2.1,
  3.4 and 3.8. The division algorithm and parity example are ours. The
  argument for extensionality under uniqueness follows Per Martin-Löf,
  *100 years of Zermelo's axiom of choice* (2009), discussion of AC!.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Types

namespace Church

/- Individuals inhabit A. Endomaps have simple type A → A. Predicates on
them have type (A → A) → Prop. We use all Lean predicates at each indicated
type and need no excluded middle for these particular proofs. -/
variable {A : Type}

/-- The predicate-quantifier definition ITERATE+ in the SEP example. -/
def Iterate (f g : A → A) : Prop :=
  ∀ P : (A → A) → Prop, P f → (∀ j, P j → P (fun x => f (j x))) → P g

/-- Weaker test. Inspect the orbit of one input at a time. -/
def Local (f g : A → A) : Prop :=
  ∀ x, ∀ P : A → Prop, P (f x) → (∀ y, P y → P (f y)) → P (g x)

/-- Index zero means one application, as required by the positive closure. -/
def power (f : A → A) : Nat → A → A
  | 0 => f
  | n + 1 => fun x => f (power f n x)

theorem uniform_iff (f g : A → A) :
    Iterate f g ↔ ∃ n, ∀ x, g x = power f n x := by
  constructor
  · intro h
    apply h (fun j => ∃ n, ∀ x, j x = power f n x) ⟨0, fun _ => rfl⟩
    rintro j ⟨n, e⟩
    exact ⟨n + 1, fun x => congrArg f (e x)⟩
  · rintro ⟨n, e⟩ P seed step
    rw [funext e]
    clear e
    induction n with
    | zero => exact seed
    | succ n ih => exact step _ ih

theorem local_iff (f g : A → A) :
    Local f g ↔ ∀ x, ∃ n, g x = power f n x := by
  constructor
  · intro h x
    apply h x (fun y => ∃ n, y = power f n x) ⟨0, rfl⟩
    rintro y ⟨n, e⟩
    exact ⟨n + 1, congrArg f e⟩
  · intro h x P seed step
    obtain ⟨n, e⟩ := h x
    rw [e]
    clear e
    induction n with
    | zero => exact seed
    | succ n ih => exact step _ ih

/-- THM15B, retaining the very same point. The invariant is a predicate
of functions. If g commutes with f, f takes a fixed point of g to another. -/
theorem fixed_point {f g : A → A} (it : Iterate f g) (x : A)
    (fixed : g x = x) (unique : ∀ y, g y = y → y = x) : f x = x := by
  have commutes := it (fun j => ∀ y, j (f y) = f (j y)) (fun _ => rfl)
    (fun _ h y => congrArg f (h y))
  exact unique _ ((commutes x).trans (congrArg f fixed))

/-- For the flip, the constant-false function passes every one-input
test and has a unique fixed point. Flip has none. Its genuine second
iterate has two fixed points, so uniqueness also does independent work. -/
theorem flip_boundary :
    let f := Bool.not
    let g := fun _ : Bool => false
    Local f g ∧ ¬Iterate f g ∧ (∀ y, g y = y ↔ y = false) ∧
    (¬∃ x, f x = x) ∧ Iterate f id ∧ id false = false ∧ id true = true := by
  intro f g
  refine ⟨?_, ?_, by decide, by decide, ?_, rfl, rfl⟩
  · apply (local_iff _ _).mpr
    intro x
    cases x
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · intro h
    have bad := fixed_point h false rfl (fun _ e => e.symm)
    contradiction
  · exact (uniform_iff _ _).mpr ⟨1, by decide⟩

end Church

namespace Dependent

/- The dependent functions (Π) and pairs (Σ) here are Lean types.
In particular an existential input carries a witness as data. Lean's
proof-irrelevant Prop is used for the external checks and Fin bounds.
The equation certificate itself is an indexed family in Type. -/

/-- Type-theoretic choice by projections. The output certificate refers
to the particular value returned by the extracted program. -/
def select {A : Type} {B : A → Type} (R : (x : A) → B x → Type)
    (input : (x : A) → Σ y : B x, R x y) :
    Σ f : ((x : A) → B x), (x : A) → R x (f x) :=
  ⟨fun x => (input x).1, fun x => (input x).2⟩

inductive Same (a : Nat) : Nat → Type where
  | refl : Same a a

def Same.ofEq {a b : Nat} (e : a = b) : Same a b := by
  cases e
  exact .refl

theorem Same.toEq {a b : Nat} (h : Same a b) : a = b := by
  cases h
  rfl

def Certificate (m n q : Nat) := Σ r : Fin m, Same (m * q + r.val) n

/-- A proof object for division by d + 1. At each successor, either
increment the remainder or carry one into the quotient. -/
def divide (d : Nat) : (n : Nat) → Σ q : Nat, Certificate (d + 1) n q
  | 0 => ⟨0, ⟨0, Nat.zero_lt_succ _⟩, .refl⟩
  | n + 1 =>
    let ⟨q, r, eq⟩ := divide d n
    if h : r.val + 1 < d + 1 then
      ⟨q, ⟨r.val + 1, h⟩, Same.ofEq (by
        change (d + 1) * q + (r.val + 1) = n + 1
        have := eq.toEq
        omega)⟩
    else
      ⟨q + 1, ⟨0, Nat.zero_lt_succ _⟩, Same.ofEq (by
        change (d + 1) * (q + 1) + 0 = n + 1
        rw [Nat.mul_succ]
        have := eq.toEq
        have := r.isLt
        omega)⟩

def division (d : Nat) : Σ f : Nat → Nat, (n : Nat) → Certificate (d + 1) n (f n) :=
  select (B := fun _ => Nat) (Certificate (d + 1)) (divide d)

/-- Bounds on the program obtained from the ΠΣ witness, together with
the obstruction if the divisor really is zero. -/
theorem division_boundary (d n : Nat) :
    let q := (division d).1 n
    (d + 1) * q ≤ n ∧ n < (d + 1) * (q + 1) ∧
    ¬Nonempty (Σ k : Nat, Certificate 0 n k) := by
  intro q
  have witness : Certificate (d + 1) n q := (division d).2 n
  obtain ⟨r, eq⟩ := witness
  have bound := r.isLt
  have e := eq.toEq
  rw [Nat.mul_succ]
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨⟨_, r, _⟩⟩
  exact Nat.not_lt_zero _ r.isLt

def Respects {A B : Type} (E : A → A → Prop) (f : A → B) :=
  ∀ i j, E i j → f i = f j

/-- Unique choice with ordinary equality on the output type. Equivalent
indices must allow the same witnesses. -/
theorem unique_choice {A B : Type} (E : A → A → Prop) (R : A → B → Type)
    (input : (x : A) → Σ y : B, R x y)
    (transport : ∀ i j, E i j → ∀ y, R i y → R j y)
    (unique : ∀ i y z, R i y → R i z → y = z) :
    Respects E (select (B := fun _ => B) R input).1 :=
  fun i j h => unique j _ _ (transport i j h _ (input i).2) (input j).2

def parity (i j : Nat) := i % 2 = j % 2
def answer (i y : Nat) := Same (i % 2) (y % 2)

/-- The same relation supports two witness programs. One retains the input,
one returns its parity. Only the second descends to parity classes. -/
theorem parity_boundary :
    let keep : (i : Nat) → Σ y : Nat, answer i y := fun i => ⟨i, .refl⟩
    let reduce : (i : Nat) → Σ y : Nat, answer i y :=
      fun i => ⟨i % 2, Same.ofEq (by omega)⟩
    (∀ i j, parity i j → ∀ y, answer i y = answer j y) ∧
    ¬Respects parity (select (B := fun _ => Nat) answer keep).1 ∧
    Respects parity (select (B := fun _ => Nat) answer reduce).1 := by
  intro keep reduce
  refine ⟨?_, ?_, fun _ _ h => h⟩
  · intro i j h y
    exact congrArg (fun n => Same n (y % 2)) h
  · intro h
    have bad : 0 = 2 := h 0 2 rfl
    contradiction

end Dependent
end Philosophy.Logic.Studies.Types
end
