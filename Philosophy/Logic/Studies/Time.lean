module

public import Init

/-!
# Waiting on a run and keeping a choice open

The linear operators follow *Temporal Logic* §4.3. They use the reflexive
order on the natural numbers, so the right side of strong until can hold
immediately. We prove its unfolding and leastness, then test a handoff
between two waiting requirements.

Section 5.4 motivates a separate CTL comparison. We generate infinite
computation trees by allowing either Boolean input at every step. A run
records only the visible light. The branching question asks what options
remain at each successor, including successors showing the very same light.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Time

/-- Truth values along a single infinite run. -/
abbrev Signal := Nat → Prop

def nextAt (p : Signal) (i : Nat) : Prop := p (i + 1)

def always (p : Signal) (i : Nat) : Prop := ∀ j, i ≤ j → p j

def strongUntil (wait goal : Signal) (i : Nat) : Prop :=
  ∃ j, i ≤ j ∧ goal j ∧ ∀ k, i ≤ k → k < j → wait k

theorem until_unfold (p q : Signal) (i : Nat) :
    strongUntil p q i ↔ q i ∨ (p i ∧ nextAt (strongUntil p q) i) := by
  constructor
  · rintro ⟨j, ij, goal, hold⟩
    rcases Nat.eq_or_lt_of_le ij with rfl | lt
    · exact Or.inl goal
    · exact Or.inr ⟨hold i (Nat.le_refl _) lt, j, lt, goal,
        fun k ik => hold k (Nat.le_trans (Nat.le_succ i) ik)⟩
  · rintro (goal | ⟨now, j, ij, goal, hold⟩)
    · exact ⟨i, Nat.le_refl _, goal, fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩
    · refine ⟨j, Nat.le_trans (Nat.le_succ i) ij, goal, ?_⟩
      intro k ik kj
      rcases Nat.eq_or_lt_of_le ik with rfl | lt
      · exact now
      · exact hold k lt kj

/-- Backward induction from the finite witness. Any predicate closed under
the two introduction rules must include every instance of strong until. -/
theorem until_least {p q candidate : Signal}
    (closed : ∀ i, q i ∨ (p i ∧ nextAt candidate i) → candidate i)
    (i : Nat) (h : strongUntil p q i) : candidate i := by
  obtain ⟨j, ij, goal, hold⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ij
  clear ij
  induction n generalizing i with
  | zero => exact closed i (Or.inl goal)
  | succ n ih =>
    have later : i < i + (n + 1) := Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)
    refine closed i (Or.inr ⟨hold i (Nat.le_refl _) later, ?_⟩)
    rw [show i + (n + 1) = i + 1 + n from (Nat.succ_add i n).symm] at goal hold
    exact ih (i + 1) goal (fun k lo => hold k (Nat.le_trans (Nat.le_succ i) lo))

/-- Can the one-step equation alone certify a reply? A permanently quiet
line allows the constant true solution although no reply ever arrives. -/
theorem unanswered :
    let quiet : Signal := fun _ => True
    let reply : Signal := fun _ => False
    let optimistic : Signal := fun _ => True
    (∀ i, optimistic i ↔ reply i ∨ (quiet i ∧ nextAt optimistic i)) ∧
    ¬ strongUntil quiet reply 0 := by
  intro quiet reply optimistic
  exact ⟨fun _ => ⟨fun _ => Or.inr ⟨trivial, trivial⟩, fun _ => trivial⟩,
    fun ⟨_, _, answer, _⟩ => answer⟩

/-- Keep a gate shut until a request is received. If each request starts
another such obligation until clearance, the gate stays shut until clearance.
The second obligation must begin at the request, including that instant. -/
theorem handoff {shut request clear : Signal} {i : Nat}
    (first : strongUntil shut request i)
    (second : always (fun j => request j → strongUntil shut clear j) i) :
    strongUntil shut clear i := by
  obtain ⟨j, ij, received, before⟩ := first
  obtain ⟨k, jk, granted, after⟩ := second j ij received
  refine ⟨k, Nat.le_trans ij jk, granted, ?_⟩
  intro t lo hi
  rcases Nat.lt_or_ge t j with lt | ge
  · exact before t lo lt
  · exact after t ge hi

/-- Starting the new obligation one tick late leaves an uncovered instant.
The gate is open at the request on tick 1. Clearance comes on tick 3. -/
theorem delayed_handoff :
    let shut : Signal := fun t => t ≠ 1
    let request : Signal := fun t => t = 1
    let clear : Signal := fun t => t = 3
    strongUntil shut request 0 ∧
    always (fun j => request j → nextAt (strongUntil shut clear) j) 0 ∧
    ¬ strongUntil shut clear 0 := by
  intro shut request clear
  refine ⟨⟨1, by decide, rfl, ?_⟩, ?_, ?_⟩
  · intro t _ lt
    exact Nat.ne_of_lt lt
  · intro j _ h
    change j = 1 at h
    subst j
    exact ⟨3, by decide, rfl, fun t gt _ => Nat.ne_of_gt gt⟩
  · rintro ⟨j, _, h, hold⟩
    change j = 3 at h
    subst j
    exact hold 1 (by decide) (by decide) rfl

namespace Tree

/-- All inputs are available at each state. Future inputs can be chosen
independently, even when a previous choice no longer affects the light. -/
structure System (S : Type) where
  advance : S → Bool → S
  light : S → Bool

variable {S : Type}

def ax (m : System S) (p : S → Prop) (s : S) : Prop :=
  ∀ b, p (m.advance s b)

def ex (m : System S) (p : S → Prop) (s : S) : Prop :=
  ∃ b, p (m.advance s b)

def walk (m : System S) (start : S) (input : Nat → Bool) : Nat → S
  | 0 => start
  | n + 1 => m.advance (walk m start input n) (input n)

def trace (m : System S) (start : S) (input : Nat → Bool) : Nat → Bool :=
  fun n => m.light (walk m start input n)

/-- A single property of visible runs, tested universally at the root. -/
def everyTrace (m : System S) (start : S) (p : (Nat → Bool) → Prop) : Prop :=
  ∀ input, p (trace m start input)

inductive Stage where
  | start
  | reserved (color : Bool)
  | undecided
  | lit (color : Bool)

open Stage

/-- Both signals display red for two ticks. One records the first input,
the other waits for the second. The chosen color then persists. -/
def signal (early : Bool) : System Stage where
  advance
    | start, b => bif early then reserved b else undecided
    | reserved color, _ => lit color
    | undecided, b => lit b
    | lit color, _ => lit color
  light
    | lit color => color
    | start => false
    | reserved _ => false
    | undecided => false

theorem after_two (early : Bool) (input : Nat → Bool) (n : Nat) :
    walk (signal early) start input (n + 2) =
      lit (bif early then input 0 else input 1) := by
  induction n with
  | zero => cases early <;> rfl
  | succ n ih =>
    rw [walk, ih]
    rfl

/-- Both controllers realize precisely the red-red-constant traces. -/
theorem same_traces (p : (Nat → Bool) → Prop) :
    everyTrace (signal true) start p ↔ everyTrace (signal false) start p := by
  have matchRun (early : Bool) (input : Nat → Bool) :
      trace (signal early) start input =
        trace (signal (!early)) start (fun _ => bif early then input 0 else input 1) := by
    funext n
    match n with
    | 0 => rfl
    | 1 => cases early <;> rfl
    | n + 2 =>
      unfold trace
      rw [after_two, after_two]
      cases early <;> rfl
  constructor
  · intro all input
    rw [matchRun false input]
    exact all _
  · intro all input
    rw [matchRun true input]
    exact all _

def greenPossibleNext (m : System Stage) (s : Stage) : Prop :=
  ex m (fun t => m.light t = true) s

/-- AX EX green asks whether every first move still leaves a route to green.
A red reservation loses that option while the visible light stays the same. -/
theorem hidden_choice :
    (∀ p, everyTrace (signal true) start p ↔ everyTrace (signal false) start p) ∧
    ax (signal false) (greenPossibleNext (signal false)) start ∧
    ¬ ax (signal true) (greenPossibleNext (signal true)) start := by
  refine ⟨same_traces, fun _ => ⟨true, rfl⟩, ?_⟩
  intro early
  obtain ⟨_, bad⟩ := early false
  cases bad

end Tree
end Philosophy.Logic.Studies.Time
