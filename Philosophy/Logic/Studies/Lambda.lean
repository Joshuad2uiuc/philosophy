module

public import Std

/-!
# Substitution and full beta reduction

Jesse Alama and Johannes Korbmacher, SEP, “The Lambda Calculus”, §§2.1,
4 and 4.2. We use zero-based indices in the style of N. G. de Bruijn
(1972), §§6–7. The nearest enclosing binder binds index 0. Larger
indices can still refer to variables outside the displayed term.

Both strategies search under abstractions. We enumerate redexes in
preorder, taking the root before function before argument. Leftmost
chooses the first and rightmost the last. The costs below count beta
contractions, with no sharing. No general normalization theorem is assumed.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Lambda

inductive Term where
  | var (i : Nat)
  | lam (body : Term)
  | app (fn arg : Term)
  deriving DecidableEq

open Term

def Free (i : Nat) : Term → Prop
  | var j => i = j
  | lam b => Free (i + 1) b
  | app f t => Free i f ∨ Free i t

/-- Make room for an extra binder, leaving locally bound indices alone. -/
def shift (cut : Nat) : Term → Term
  | var i => var (if i < cut then i else i + 1)
  | lam b => lam (shift (cut + 1) b)
  | app f t => app (shift cut f) (shift cut t)

def under (σ : Nat → Term) : Nat → Term
  | 0 => var 0
  | i + 1 => shift 0 (σ i)

def subst (σ : Nat → Term) : Term → Term
  | var i => σ i
  | lam b => lam (subst (under σ) b)
  | app f t => app (subst σ f) (subst σ t)

/-- Remove a binder, replacing its variable and lowering outer indices. -/
def beta (body arg : Term) := subst (fun | 0 => arg | i+1 => var i) body

theorem free_shift (t : Term) (cut i : Nat) (le : cut ≤ i) :
    Free (i + 1) (shift cut t) ↔ Free i t := by
  induction t generalizing cut i with
  | var j =>
    simp only [shift, Free]
    split <;> omega
  | lam b ih => exact ih _ _ (Nat.succ_le_succ le)
  | app f t hf ht => exact or_congr (hf _ _ le) (ht _ _ le)

theorem free_subst (t : Term) (σ : Nat → Term) (i : Nat) :
    Free i (subst σ t) ↔ ∃ j, Free j t ∧ Free i (σ j) := by
  induction t generalizing σ i with
  | var j => simp [subst, Free]
  | app f t hf ht =>
    simp only [subst, Free, hf, ht, or_and_right, exists_or]
  | lam b ih =>
    simp only [subst, Free, ih]
    constructor
    · rintro ⟨_ | j, h, k⟩
      · exact (Nat.succ_ne_zero _ k).elim
      · exact ⟨j, h, (free_shift _ 0 i (Nat.zero_le _)).mp k⟩
    · rintro ⟨j, h, k⟩
      exact ⟨j+1, h, (free_shift _ 0 i (Nat.zero_le _)).mpr k⟩

/-- An argument contributes its free variables exactly when the binder
is used. Free variables of the abstraction survive in either case. -/
theorem free_beta (body arg : Term) (i : Nat) :
    Free i (beta body arg) ↔ Free i (lam body) ∨ (Free 0 body ∧ Free i arg) := by
  rw [beta, free_subst]
  constructor
  · rintro ⟨_ | j, h, k⟩
    · exact .inr ⟨h, k⟩
    · change i = j at k
      subst j
      exact .inl h
  · rintro (h | ⟨h, k⟩)
    · exact ⟨i+1, h, rfl⟩
    · exact ⟨0, h, k⟩

/-- Two occurrences can lead to the same term. Keep both contractions.
A self-loop is a step, so an empty list alone means normal form. -/
def choices : Term → List Term
  | var _ => []
  | lam b => (choices b).map lam
  | app f t =>
    let root := match f with
      | lam b => [beta b t]
      | _ => []
    root ++ (choices f).map (fun g => app g t) ++ (choices t).map (app f)

inductive Order where | leftmost | rightmost

def nextStep (order : Order) (t : Term) : Option Term :=
  match order with
  | .leftmost => (choices t).head?
  | .rightmost => (choices t).getLast?

/-- Exactly n contractions. None means that the term stopped earlier. -/
def run (order : Order) : Nat → Term → Option Term
  | 0, t => some t
  | n+1, t => (nextStep order t).bind (run order n)

def Normal : Term → Prop
  | var _ => True
  | lam b => Normal b
  | app f t => (∀ b, f ≠ lam b) ∧ Normal f ∧ Normal t

theorem stops_iff (order : Order) (t : Term) : nextStep order t = none ↔ Normal t := by
  have empty : choices t = [] ↔ Normal t := by
    induction t with
    | var i => simp [choices, Normal]
    | lam b ih => simpa only [choices, List.map_eq_nil_iff, Normal] using ih
    | app f t hf ht =>
      simp only [choices, List.append_eq_nil_iff, List.map_eq_nil_iff, hf, ht, Normal]
      cases f <;> simp
  cases order <;> simpa [nextStep] using empty

theorem free_of_contraction {t u : Term} {i : Nat} (step : u ∈ choices t) (h : Free i u) :
    Free i t := by
  induction t generalizing u i with
  | var => simp [choices] at step
  | lam b ih =>
    obtain ⟨b', hb, rfl⟩ := List.mem_map.mp step
    exact ih hb (i := i + 1) h
  | app f t hf ht =>
    simp only [choices, List.mem_append, List.mem_map] at step
    rcases step with ((root | ⟨_, l, rfl⟩) | ⟨_, r, rfl⟩)
    · cases f with
      | var | app => contradiction
      | lam b =>
        obtain rfl := List.mem_singleton.mp root
        exact ((free_beta b t i).mp h).imp id And.right
    · exact Or.imp (hf l) id h
    · exact Or.imp id (ht r) h

/-- Neither strategy introduces a new free variable in any finite run. -/
theorem free_of_run {order : Order} {n i : Nat} {t u : Term}
    (steps : run order n t = some u) (h : Free i u) : Free i t := by
  induction n generalizing t with
  | zero =>
    cases steps
    exact h
  | succ n ih =>
    rw [run] at steps
    cases e : nextStep order t with
    | none => simp [e] at steps
    | some v =>
      rw [e] at steps
      have mem : v ∈ choices t := by
        cases order
        · exact List.mem_of_head? e
        · exact List.mem_of_getLast? e
      exact free_of_contraction mem (ih steps)

/-- Apply λx.λy.x y to a free y, then supply z. Capturing the first y
would give z z. The actual term retains the free y and gives y z. -/
theorem capture_boundary :
    let body := lam (app (var 1) (var 0))
    let result := beta body (var 0)
    let captured := lam (app (var 0) (var 0))
    Free 0 result ∧ ¬Free 0 captured ∧
      nextStep .leftmost (app result (var 1)) = some (app (var 0) (var 1)) ∧
      nextStep .leftmost (app captured (var 1)) = some (app (var 1) (var 1)) := by
  intro body result captured
  refine ⟨?_, by simp [captured, Free], rfl, rfl⟩
  exact (free_beta body (var 0) 0).mpr (.inr ⟨.inl rfl, rfl⟩)

def omegaTerm : Term :=
  let self := lam (app (var 0) (var 0))
  app self self

/-- The term K I Ω from SEP §4.2. The two redexes at the start are
K I and Ω. Reducing Ω reproduces the entire input. -/
def discardLoop : Term :=
  app (app (lam (lam (var 1))) (lam (var 0))) omegaTerm

theorem strategy_boundary :
    run .leftmost 2 discardLoop = some (lam (var 0)) ∧ Normal (lam (var 0)) ∧
    (∀ n, run .rightmost n discardLoop = some discardLoop) ∧ ¬Normal discardLoop := by
  refine ⟨rfl, trivial, ?_, ?_⟩
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have loop : nextStep .rightmost discardLoop = some discardLoop := rfl
      rw [run, loop]
      exact ih
  · intro h
    have empty := (stops_iff .rightmost _).mpr h
    have loop : nextStep .rightmost discardLoop = some discardLoop := rfl
    rw [loop] at empty
    contradiction

/-- A terminating comparison. In (λx. z x x) ((λy. y) w) leftmost
duplicates the reducible argument. Rightmost evaluates it once. -/
theorem duplication_cost :
    let t := app (lam (app (app (var 1) (var 0)) (var 0))) (app (lam (var 0)) (var 1))
    let answer := app (app (var 0) (var 1)) (var 1)
    run .leftmost 3 t = some answer ∧ run .rightmost 2 t = some answer ∧
      run .leftmost 2 t ≠ some answer ∧ Normal answer := by
  intro t answer
  refine ⟨rfl, rfl, ?_, ?_⟩
  · decide
  · simp [answer, Normal]

end Philosophy.Logic.Studies.Lambda
end
