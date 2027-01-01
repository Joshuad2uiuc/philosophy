module

public import Std

/-!
# Turing — Undecidability and the halting problem

Can a halting tester answer some questions correctly without ever giving a wrong answer?
-/

@[expose] public section
namespace Philosophy.Arguments.Halting

namespace Reconstruction

/- Finite program text, unbounded natural-number registers. The output
   pulse is observable but never changes a register or redirects execution. -/

inductive Cmd where
  | skip
  | tick
  | inc (i : Nat)
  | dec (i : Nat)
  | copy (src dst : Nat)
  | seq (first second : Cmd)
  | loop (i : Nat) (body : Cmd)

open Cmd
abbrev State := Nat → Nat
def put (s : State) (i x : Nat) : State := fun j => if j = i then x else s j
def input (x : Nat) : State := fun i => if i = 0 then x else 0
def query (p x : Nat) := put (input p) 1 x

/-- Fuel bounds derivation depth. Both subcomputations receive the
    predecessor fuel. Failure reports exhaustion, never divergence. -/
def run : Nat → Cmd → State → Option State
  | 0, _, _ => none
  | _+1, skip, s | _+1, tick, s => some s
  | _+1, inc i, s => some (put s i (s i + 1))
  | _+1, dec i, s => some (put s i (s i - 1))
  | _+1, copy i j, s => some (put s j (s i))
  | f+1, seq a b, s => (run f a s).bind (run f b)
  | f+1, loop i a, s =>
    if s i = 0 then some s else (run f a s).bind (run f (loop i a))

def Exec (a : Cmd) (s t : State) := ∃ f, run f a s = some t
def Stops (a : Cmd) (s : State) := ∃ t, Exec a s t
def Halts (a : Cmd) (x : Nat) := Stops a (input x)

variable {a b : Cmd} {s t u : State} {f g : Nat}

theorem bind_iff {r : Option State} {next : State → Option State} :
    r.bind next = some t ↔ ∃ v, r = some v ∧ next v = some t := by
  cases r <;> simp

theorem extra_fuel (h : run f a s = some t) : run (f+1) a s = some t := by
  induction f generalizing a s t with
  | zero => cases h
  | succ f ih =>
    cases a with
    | seq a b =>
      rw [run, bind_iff] at h ⊢
      obtain ⟨v, l, r⟩ := h
      exact ⟨v, ih l, ih r⟩
    | loop i a =>
      rw [run] at h ⊢
      split
      · rename_i z
        exact (ite_eq_left z).symm.trans h
      · rename_i nz
        rw [ite_eq_right nz, bind_iff] at h
        obtain ⟨v, l, r⟩ := h
        exact bind_iff.mpr ⟨v, ih l, ih r⟩
    | _ => exact h

theorem monotone (h : run f a s = some t) (e : f ≤ g) : run g a s = some t := by
  induction e with
  | refl => exact h
  | step _ i => exact extra_fuel i

theorem deterministic (x : Exec a s t) (y : Exec a s u) : t = u := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  exact Option.some.inj ((monotone x (Nat.le_max_left i j)).symm.trans
    (monotone y (Nat.le_max_right i j)))

theorem seq_iff : Exec (seq a b) s t ↔ ∃ v, Exec a s v ∧ Exec b v t := by
  constructor
  · rintro ⟨f, h⟩
    cases f with
    | zero => cases h
    | succ f =>
      rw [run, bind_iff] at h
      obtain ⟨v, x, y⟩ := h
      exact ⟨v, ⟨f, x⟩, f, y⟩
  · rintro ⟨v, ⟨i, x⟩, ⟨j, y⟩⟩
    refine ⟨max i j + 1, ?_⟩
    rw [run, bind_iff]
    exact ⟨v, monotone x (Nat.le_max_left _ _), monotone y (Nat.le_max_right _ _)⟩

theorem copy_iff {i j : Nat} : Exec (copy i j) s t ↔ t = put s j (s i) := by
  constructor
  · intro e
    exact deterministic e ⟨1, rfl⟩
  · rintro rfl
    exact ⟨1, rfl⟩

def spin := loop 0 skip

theorem spin_iff : Stops spin s ↔ s 0 = 0 := by
  constructor
  · rintro ⟨t, f, h⟩
    induction f with
    | zero => cases h
    | succ f ih =>
      unfold spin at h
      rw [run] at h
      split at h
      · assumption
      · obtain ⟨v, l, r⟩ := bind_iff.mp h
        have eq : v = s := deterministic (a := skip) ⟨f, l⟩ ⟨1, rfl⟩
        subst v
        exact ih r
  · intro z
    exact ⟨s, 1, by simp [spin, run, z]⟩

/- An actual numbering of the instruction trees. Empty gaps among
   natural numbers will never be submitted to the alleged decider. -/

def pack (x y : Nat) := (x+y)*(x+y) + y

theorem pack_strict {x y r t : Nat} (h : x+y < r+t) : pack x y < pack r t := by
  have b := Nat.mul_le_mul (show x+y+1 ≤ r+t from h) (show x+y+1 ≤ r+t from h)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at b
  unfold pack
  omega

theorem pack_eq {x y r t : Nat} : pack x y = pack r t ↔ x = r ∧ y = t := by
  constructor
  · intro h
    have sum : x+y = r+t := by
      rcases Nat.lt_trichotomy (x+y) (r+t) with l | eq | g
      · exact False.elim ((Nat.ne_of_lt (pack_strict l)) h)
      · exact eq
      · exact False.elim ((Nat.ne_of_lt (pack_strict g)) h.symm)
    unfold pack at h
    rw [sum] at h
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

def code : Cmd → Nat
  | skip => pack 0 0
  | tick => pack 1 0
  | inc i => pack 2 i
  | dec i => pack 3 i
  | copy i j => pack 4 (pack i j)
  | seq p q => pack 5 (pack (code p) (code q))
  | loop i p => pack 6 (pack i (code p))

theorem numbering (h : code a = code b) : a = b := by
  induction a generalizing b <;> cases b <;>
    simp only [code, pack_eq] at h <;> first | rfl | grind

/- The diagonal program can be written in the same language. Copy the
   incoming number into register 1 and execute the proposed decider. -/
def diagonal (c : Cmd) := seq (copy 0 1) (seq c spin)

theorem diagonal_iff (c : Cmd) (x : Nat) :
    Halts (diagonal c) x ↔ ∃ t, Exec c (query x x) t ∧ t 0 = 0 := by
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨v, first, rest⟩ := seq_iff.mp h
    have eq : v = query x x := copy_iff.mp first
    subst v
    obtain ⟨t, ran, spun⟩ := seq_iff.mp rest
    exact ⟨t, ran, spin_iff.mp ⟨u, spun⟩⟩
  · rintro ⟨t, ran, z⟩
    obtain ⟨u, e⟩ := spin_iff.mpr z
    exact ⟨u, seq_iff.mpr ⟨query x x, copy_iff.mpr rfl, seq_iff.mpr ⟨t, ran, e⟩⟩⟩

def Honest (goal : Cmd → Nat → Prop) (c : Cmd) :=
  ∀ p x t, Exec c (query (code p) x) t → (t 0 ≠ 0 ↔ goal p x)

def Total (c : Cmd) := ∀ p x, Stops c (query (code p) x)
def Decides (goal : Cmd → Nat → Prop) (c : Cmd) := Honest goal c ∧ Total c

/-- A semantic reduction which works even when the test program is
    partial. Specialize wrap to the identity to get the halting result. -/
theorem forced_gap {goal : Cmd → Nat → Prop} (wrap : Cmd → Cmd)
    (simulate : ∀ p x, goal (wrap p) x ↔ Halts p x)
    {c : Cmd} (h : Honest goal c) :
    let i := code (wrap (diagonal c))
    ¬ Stops c (query i i) ∧ ¬ Halts (diagonal c) i := by
  let p := wrap (diagonal c)
  let i := code p
  have gap : ¬ Stops c (query i i) := by
    rintro ⟨t, ran⟩
    have correct : t 0 ≠ 0 ↔ Halts (diagonal c) i :=
      (h p i t ran).trans (simulate _ _)
    by_cases z : t 0 = 0
    · exact correct.mpr ((diagonal_iff c i).mpr ⟨t, ran, z⟩) z
    · obtain ⟨u, ran', zero⟩ := (diagonal_iff c i).mp (correct.mp z)
      exact z (deterministic ran ran' ▸ zero)
  refine ⟨gap, ?_⟩
  intro stops
  obtain ⟨t, ran, _⟩ := (diagonal_iff c i).mp stops
  exact gap ⟨t, ran⟩

theorem no_decider : ¬ ∃ c, Decides Halts c := by
  rintro ⟨c, sound, total⟩
  exact (forced_gap id (fun _ _ => Iff.rfl) sound).1
    (total (diagonal c) (code (diagonal c)))

/-- Even returning at all exactly on the nonhalting inputs is impossible. -/
theorem no_negative_recognizer :
    ¬ ∃ c, ∀ p x, Stops c (query (code p) x) ↔ ¬ Halts p x := by
  rintro ⟨c, test⟩
  let a := seq (copy 0 1) c
  let i := code a
  have same : Halts a i ↔ Stops c (query i i) := by
    constructor
    · rintro ⟨u, h⟩
      obtain ⟨t, first, rest⟩ := seq_iff.mp h
      have eq : t = query i i := copy_iff.mp first
      exact ⟨u, eq ▸ rest⟩
    · rintro ⟨u, h⟩
      exact ⟨u, seq_iff.mpr ⟨_, copy_iff.mpr rfl, h⟩⟩
  exact iff_not_self (same.trans (test a i))

/- Finite output prefixes do not require the remainder to terminate. -/
inductive Pulse : Cmd → State → Prop where
  | tick {s : State} : Pulse Cmd.tick s
  | early {a b : Cmd} {s : State} : Pulse a s → Pulse (seq a b) s
  | late {a b : Cmd} {s u : State} : Exec a s u → Pulse b u → Pulse (seq a b) s
  | first {a : Cmd} {i : Nat} {s : State} :
    s i ≠ 0 → Pulse a s → Pulse (loop i a) s
  | later {a : Cmd} {i : Nat} {s u : State} :
    s i ≠ 0 → Exec a s u → Pulse (loop i a) u → Pulse (loop i a) s

def Emits (a : Cmd) (x : Nat) := Pulse a (input x)
def silent : Cmd → Cmd
  | tick => skip
  | seq p q => seq (silent p) (silent q)
  | loop i p => loop i (silent p)
  | p => p

def Quiet : Cmd → Prop
  | tick => False
  | seq p q => Quiet p ∧ Quiet q
  | loop _ p => Quiet p
  | _ => True

theorem quiet (c : Cmd) : Quiet (silent c) := by
  induction c <;> simp_all [silent, Quiet]

theorem cannot_pulse (h : Pulse a s) : ¬ Quiet a := by
  induction h with
  | tick => exact fun h => h
  | early _ i => exact fun h => i h.1
  | late _ _ i => exact fun h => i h.2
  | first _ _ i => exact i
  | later _ _ _ i => exact i

theorem erase_output (f : Nat) (c : Cmd) (s : State) :
    run f (silent c) s = run f c s := by
  induction f generalizing c s with
  | zero => rfl
  | succ f ih =>
    cases c with
    | seq p q =>
      rw [silent, run, run, ih, show run f (silent q) = run f q from funext (ih q)]
    | loop i p =>
      have next : run f (loop i (silent p)) = run f (loop i p) := funext (ih (loop i p))
      rw [silent, run, run, ih, next]
    | _ => rfl

def announceStop (c : Cmd) := seq (silent c) tick

theorem print_reduction (c : Cmd) (x : Nat) :
    Emits (announceStop c) x ↔ Halts c x := by
  constructor
  · intro h
    cases h with
    | early first => exact False.elim (cannot_pulse first (quiet c))
    | @late _ _ _ t ran _ =>
      obtain ⟨f, h⟩ := ran
      exact ⟨t, f, (erase_output f c _).symm.trans h⟩
  · rintro ⟨t, f, h⟩
    exact Pulse.late (u := t) ⟨f, (erase_output f c _).trans h⟩ .tick

theorem no_print_decider : ¬ ∃ c, Decides Emits c := by
  rintro ⟨c, sound, total⟩
  let p := announceStop (diagonal c)
  exact (forced_gap announceStop print_reduction sound).1 (total p (code p))

theorem prints_and_spins :
    Emits (seq tick spin) 1 ∧ ¬ Halts (seq tick spin) 1 := by
  refine ⟨Pulse.early .tick, ?_⟩
  rintro ⟨u, h⟩
  obtain ⟨v, ran, spun⟩ := seq_iff.mp h
  have eq : v = input 1 := deterministic ran ⟨1, rfl⟩
  subst v
  exact Nat.one_ne_zero (spin_iff.mp ⟨u, spun⟩)

/- The bounded test is executable on syntax in Lean. A missed deadline
   never supplies a general negative answer. -/
def within (depth : Nat) (a : Cmd) (x : Nat) :=
  (run depth a (input x)).isSome

theorem eventually (a : Cmd) (x : Nat) :
    Halts a x ↔ ∃ depth, ∀ f ≥ depth, within f a x = true := by
  constructor
  · rintro ⟨t, depth, done⟩
    exact ⟨depth, fun f h => by rw [within, monotone done h]; rfl⟩
  · rintro ⟨d, h⟩
    have yes := h d (Nat.le_refl _)
    unfold within at yes
    cases e : run d a (input x) with
    | none => rw [e] at yes; contradiction
    | some t => exact ⟨t, d, e⟩

def countdown := loop 0 (dec 0)

theorem decrement_input (x : Nat) :
    put (input (x+1)) 0 (input (x+1) 0 - 1) = input x := by
  funext j
  cases j <;> simp [input, put]

theorem exact_deadline (x f : Nat) :
    run f countdown (input x) = if x < f then some (input 0) else none := by
  induction x generalizing f with
  | zero =>
    cases f with
    | zero => rfl
    | succ n => simp [countdown, run, input]
  | succ x ih =>
    cases f with
    | zero => rfl
    | succ f =>
      have nz : input (x+1) 0 ≠ 0 := Nat.succ_ne_zero x
      unfold countdown
      rw [run, ite_eq_right nz]
      cases f with
      | zero => simp [run]
      | succ n =>
        rw [run, decrement_input]
        change run (n+1) countdown (input x) = _
        simp only [ih, Nat.succ_lt_succ_iff]

theorem timeouts (f : Nat) : within f countdown f = false ∧ Halts countdown f := by
  constructor
  · simp [within, exact_deadline]
  · exact ⟨input 0, f+1, by simp [exact_deadline]⟩

def LoopFree : Cmd → Prop
  | loop _ _ => False
  | seq p q => LoopFree p ∧ LoopFree q
  | _ => True

theorem straight_line (h : LoopFree a) (s : State) : Stops a s := by
  induction a generalizing s with
  | loop => exact False.elim h
  | seq p q i j =>
    obtain ⟨u, hu⟩ := i h.1 s
    obtain ⟨v, hv⟩ := j h.2 u
    exact ⟨v, seq_iff.mpr ⟨u, hu, hv⟩⟩
  | _ => exact ⟨_, 1, rfl⟩

theorem restricted_decider :
    Total (inc 0) ∧ ∀ p x t, LoopFree p → Exec (inc 0) (query (code p) x) t →
      (t 0 ≠ 0 ↔ Halts p x) := by
  refine ⟨fun _ _ => ⟨_, 1, rfl⟩, ?_⟩
  intro p x t h ran
  have eq : t = put (query (code p) x) 0 (query (code p) x 0 + 1) :=
    deterministic ran ⟨1, rfl⟩
  exact ⟨fun _ => straight_line h _, fun _ => by simp [eq, put]⟩

/-- A sound partial program: answer yes on the code of skip, loop on
    every other valid code. Its domain is nonempty. -/
def cautious := seq spin (inc 0)

theorem partial_witness :
    Honest Halts cautious ∧ ∀ x, Stops cautious (query (code skip) x) := by
  constructor
  · intro p x t h
    obtain ⟨v, first, next⟩ := seq_iff.mp h
    have isSkip : p = skip := numbering (spin_iff.mp ⟨v, first⟩)
    have eq : t = put v 0 (v 0 + 1) := deterministic next ⟨1, rfl⟩
    subst p
    exact ⟨fun _ => ⟨_, 1, rfl⟩, fun _ => by simp [eq, put]⟩
  · intro x
    obtain ⟨v, first⟩ := (spin_iff (s := query (code skip) x)).mpr rfl
    exact ⟨_, seq_iff.mpr ⟨v, first, 1, rfl⟩⟩

end Reconstruction

end Philosophy.Arguments.Halting
end
