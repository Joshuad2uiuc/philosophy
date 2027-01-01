module

public import Std

/-!
# How far do predicates determine an individual?

Whitehead and Russell, *Principia Mathematica* I (1910), Introduction,
ch. II, §§V–VI, pp. 55–60. Compare Bernard Linsky and Andrew David Irvine,
SEP, “Principia Mathematica”, §4.1.2, including the Church-style reconstruction
of ramified types, reducibility (*12·1) and identity (*13·01).

We keep one simple type of unary propositional functions on individuals.
The Introduction calls those of the least possible order predicative.
Section *12 also uses a narrower matrix criterion (p. 172). Our fragment
has no individual quantifiers, so first-order bodies are quantifier-free.

This is a reconstruction with extension families and an explicit syntax.
Only predicate quantification and implication are included. There are no
classes, function arguments to functions, or object-language quantifiers
over all orders at once. Quantification over natural numbers below makes
claims *about* the separate orders. The finite comparison is our own.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Ramification

/-- Two individual variables. Abstraction is over x, with a as parameter. -/
inductive Argument where | x | a

/-- Predicate variables use indices. Index 0 denotes the nearest binder.
The binder `allPred k` ranges over predicates of order k + 1. Free
predicate parameters have order one. -/
inductive Body where
  | test (index : Nat) (arg : Argument)
  | imp (p q : Body)
  | allPred (k : Nat) (p : Body)

open Body

/-- The minimum order of the unary abstraction. Binding even several
variables of one fixed order incurs only one rise above that order. -/
def order : Body → Nat
  | test _ _ => 1
  | imp p q => max (order p) (order q)
  | allPred k p => max (k + 2) (order p)

/-- Check the comprehension bound directly. Each quantified predicate
has strictly smaller order than the proposed abstraction. -/
def Allowed (n : Nat) : Body → Prop
  | test _ _ => 1 ≤ n
  | imp p q => Allowed n p ∧ Allowed n q
  | allPred k p => k + 1 < n ∧ Allowed n p

theorem allowed_iff (n : Nat) (p : Body) : Allowed n p ↔ order p ≤ n := by
  induction p with
  | test => rfl
  | imp p q hp hq => simp only [Allowed, order, hp, hq]; omega
  | allPred k p hp => simp only [Allowed, order, hp]; omega

/-- The same family of simple functions A → Prop is available for
interpretation at each positive order. F n selects its admitted members. -/
abbrev Hierarchy (A : Type) := Nat → (A → Prop) → Prop

variable {A : Type} {F : Hierarchy A}

/-- All interpretations have one individual argument x, independent of
the order of bound predicates. -/
def denote (F : Hierarchy A) (env : Nat → A → Prop) (a : A) : Body → A → Prop
  | test i .x, x => env i x
  | test i .a, _ => env i a
  | imp p q, x => denote F env a p x → denote F env a q x
  | allPred k p, x =>
    ∀ P, F (k + 1) P → denote F (fun | 0 => P | i+1 => env i) a p x

/-- Comprehension for this grammar at its computed orders. -/
def Comprehension (F : Hierarchy A) : Prop :=
  ∀ env, (∀ i, F 1 (env i)) → ∀ a p, F (order p) (denote F env a p)

/-- Equal extensions do not force equal orders. Compare P(x) with
∀Q of order one, Q(x) → P(x). The constantly true Q is enough. -/
theorem same_extension (comp : Comprehension F) (top : F 1 (fun _ => True))
    (P : A → Prop) (pred : F 1 P) (a : A) :
    let low := test 0 .x
    let high := allPred 0 (imp (test 0 .x) (test 1 .x))
    order low = 1 ∧ order high = 2 ∧ ¬Allowed 1 high ∧
      F 2 (denote F (fun _ => P) a high) ∧
      ∀ z, denote F (fun _ => P) a low z ↔ denote F (fun _ => P) a high z := by
  intro low high
  refine ⟨rfl, rfl, fun h => Nat.lt_irrefl _ h.1, comp _ (fun _ => pred) a high, ?_⟩
  exact fun _ => ⟨fun h _ _ _ => h, fun h => h _ top trivial⟩

/-- The directional test used for identity in *13·01 when n = 1. -/
def Carries (F : Hierarchy A) (n : Nat) (a b : A) :=
  ∀ P, F n P → P a → P b

/-- The property of having every order-(k+1) property of a. -/
def profile (k : Nat) := allPred k (imp (test 0 .a) (test 0 .x))

/-- Quantification produces the very test needed to descend one order.
This is the argument on p. 60. No appeal to reducibility is needed. -/
theorem descend (comp : Comprehension F) (top : F 1 (fun _ => True))
    (k : Nat) (a b : A) :
    order (profile k) = k + 2 ∧ ¬Allowed (k + 1) (profile k) ∧
    (Carries F (k + 2) a b → Carries F (k + 1) a b) := by
  have eq : order (profile k) = k + 2 := by simp [profile, order]
  refine ⟨eq, fun h => Nat.lt_irrefl _ h.1, ?_⟩
  intro h
  have test := comp _ (fun _ => top) a (profile k)
  rw [eq] at test
  exact h _ test (fun _ _ h => h)

/-- Unary instance of reducibility at one chosen order. The result is
coextension, with no change to the original expression's formation rule. -/
def Reduces (F : Hierarchy A) (n : Nat) :=
  ∀ P, F n P → ∃ Q, F 1 Q ∧ ∀ x, P x ↔ Q x

theorem ascend {n : Nat} (reduce : Reduces F n) {a b : A}
    (low : Carries F 1 a b) : Carries F n a b := by
  intro P hp ha
  obtain ⟨Q, hq, eq⟩ := reduce P hp
  exact (eq b).mpr (low Q hq ((eq a).mp ha))

/-- At first order keep exactly the predicates invariant under E. Allow
every extension from order two onward. Order zero is unused. -/
def stratified (E : A → A → Prop) : Hierarchy A :=
  fun n P => n = 1 → ∀ u v, E u v → (P u ↔ P v)

theorem stratified_comprehension (E : A → A → Prop) : Comprehension (stratified E) := by
  intro env h a p
  induction p with
  | test i arg =>
    intro _ u v e
    cases arg with
    | x => exact h i rfl u v e
    | a => exact Iff.rfl
  | imp p q l r =>
    intro eq u v e
    have pos (p : Body) : 1 ≤ order p := by
      induction p <;> simp only [order] <;> omega
    change max (order p) (order q) = 1 at eq
    have hp := pos p
    have hq := pos q
    exact imp_congr (l (by omega) u v e) (r (by omega) u v e)
  | allPred k p =>
    intro eq
    change max (k + 2) (order p) = 1 at eq
    omega

/-- A comparison that leaves the first-order tests fixed and admits
only E-invariant extensions at every higher order. -/
def uniform (E : A → A → Prop) : Hierarchy A :=
  fun _ P => ∀ u v, E u v → (P u ↔ P v)

theorem uniform_comprehension (E : A → A → Prop) : Comprehension (uniform E) := by
  intro env h a p
  induction p generalizing env with
  | test i arg =>
    cases arg with
    | x => exact h i
    | a => exact fun _ _ _ => Iff.rfl
  | imp _ _ l r =>
    exact fun u v e => imp_congr (l env h u v e) (r env h u v e)
  | allPred k p ih =>
    intro u v e
    have pointwise (P : A → Prop) (hp : uniform E (k + 1) P) :=
      ih (fun | 0 => P | i+1 => env i) (by
        intro i
        cases i with
        | zero => exact hp
        | succ i => exact h i) u v e
    exact ⟨fun g P hp => (pointwise P hp).mp (g P hp),
      fun g P hp => (pointwise P hp).mpr (g P hp)⟩

theorem uniform_reduces (E : A → A → Prop) (n : Nat) : Reduces (uniform E) n :=
  fun P h => ⟨P, h, fun _ => Iff.rfl⟩

/-- Two bits encode each individual. At first order only the first bit
is observable. Add second-order tests of the second bit and the inference
to higher-order agreement fails. Both hierarchies still satisfy our
comprehension condition. The new test is admitted as an extension, with
no claim that its expression is definable in the smaller vocabulary. -/
theorem reducibility_boundary :
    let E := fun u v : Bool × Bool => u.1 = v.1
    let F := uniform E
    let G := stratified E
    let u := (false, false)
    let v := (false, true)
    Comprehension F ∧ Comprehension G ∧ (∀ P, F 1 P ↔ G 1 P) ∧
    Reduces F 2 ∧ ¬Reduces G 2 ∧
    Carries F 1 u v ∧ Carries G 1 u v ∧ Carries F 2 u v ∧ ¬Carries G 2 u v := by
  intro E F G u v
  have low : Carries F 1 u v := fun _ hp => (hp u v rfl).mp
  have same : Carries G 1 u v := fun _ hp => (hp rfl u v rfl).mp
  have fail : ¬Carries G 2 u v := by
    intro h
    have bad : true = false := h (fun z => z.2 = false) (fun e => by contradiction) rfl
    contradiction
  exact ⟨uniform_comprehension E, stratified_comprehension E,
    fun _ => ⟨fun h _ => h, fun h => h rfl⟩, uniform_reduces E 2,
    fun red => fail (ascend red same), low, same, ascend (uniform_reduces E 2) low, fail⟩

end Philosophy.Logic.Studies.Ramification
end
