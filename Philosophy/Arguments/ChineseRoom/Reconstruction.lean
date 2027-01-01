module

public import Std
import Philosophy.Logic.Paths

/-!
# Searle — The Chinese Room

If the person who memorizes the entire procedure understands no Chinese, whose understanding
does that rule out?
-/

@[expose] public section
namespace Philosophy.Arguments.ChineseRoom

/-!
Searle's restaurant stories, internalization, and the systems reply.
First verify a toy script and its two physical layouts. Then quantify
over attributions of understanding to explicitly distinct roles.
-/
namespace Reconstruction

/-- The first two shapes encode complete stories. The question asks
whether the diner ate. A fresh story replaces the previous one. -/
inductive Card where | shapeA | shapeB | query | clear
inductive Slip where | ack | no | yes | unknown

structure Machine (S : Type) where
  start : S
  step : S → Card → S
  reply : S → Card → Slip

variable {S T J : Type}

def script : Machine (Option Bool) where
  start := none
  step prior c := match c with
    | .shapeA => some false
    | .shapeB => some true
    | .query => prior
    | .clear => none
  reply prior c := match c, prior with
    | .query, some false => .no
    | .query, some true => .yes
    | .query, none => .unknown
    | _, _ => .ack

/-- Testers can change their next move after seeing any reply. -/
inductive Test (J : Type) where
  | stop (j : J)
  | send (c : Card) (next : Slip → Test J)

def conduct (m : Machine S) (s : S) : Test J → J
  | .stop j => j
  | .send c next => conduct m (m.step s c) (next (m.reply s c))

structure Implements (m : Machine S) (spec : Machine T) (read : S → T) : Prop where
  init : read m.start = spec.start
  update : ∀ s c, read (m.step s c) = spec.step (read s) c
  output : ∀ s c, m.reply s c = spec.reply (read s) c

theorem all_exchanges {m : Machine S} {spec : Machine T} {read : S → T}
    (ok : Implements m spec read) (t : Test J) (s : S) :
    conduct m s t = conduct spec (read s) t := by
  induction t generalizing s with
  | stop => rfl
  | send c next ih =>
    rw [conduct, conduct, ok.output, ih, ok.update]

inductive Stamp where | blank | circle | bar
inductive Layout where | ledger | memorized

def Storage : Layout → Type
  | .ledger => Nat × Stamp
  | .memorized => Stamp × Nat

def save : (l : Layout) → Nat → Stamp → Storage l
  | .ledger, n, s => (n, s)
  | .memorized, n, s => (s, n)

def tick : (l : Layout) → Storage l → Nat
  | .ledger, state => state.1
  | .memorized, state => state.2

def inscription : (l : Layout) → Storage l → Stamp
  | .ledger, state => state.2
  | .memorized, state => state.1

def write (s : Stamp) : Card → Stamp
  | .shapeA => .circle
  | .shapeB => .bar
  | .query => s
  | .clear => .blank

def issue (s : Stamp) : Card → Slip
  | .query => match s with
    | .blank => .unknown
    | .circle => .no
    | .bar => .yes
  | _ => .ack

/-- The counter tracks work but is immaterial to the answering policy. -/
def room (l : Layout) : Machine (Storage l) where
  start := save l 0 .blank
  step state c := save l (tick l state + 1) (write (inscription l state) c)
  reply state c := issue (inscription l state) c

def meaning : Stamp → Option Bool
  | .blank => none
  | .circle => some false
  | .bar => some true

def readBack (l : Layout) (s : Storage l) := meaning (inscription l s)
def Runs (l : Layout) := Implements (room l) script (readBack l)

theorem both_run (l : Layout) : Runs l := by
  constructor
  · cases l <;> rfl
  · intro s c
    cases l <;> cases c <;> rfl
  · intro s c
    change issue (inscription l s) c = script.reply (meaning (inscription l s)) c
    cases inscription l s <;> cases c <;> rfl

theorem answers (l : Layout) (t : Test J) :
    conduct (room l) (room l).start t = conduct script script.start t := by
  rw [all_exchanges (both_run l), (both_run l).init]

theorem internalization (t : Test J) :
    conduct (room .ledger) (room .ledger).start t =
    conduct (room .memorized) (room .memorized).start t :=
  (answers .ledger t).trans (answers .memorized t).symm

def askAfter (story : Card) : Test Slip :=
  .send story (fun _ => .send .query Test.stop)

theorem restaurants (l : Layout) :
    conduct (room l) (room l).start (askAfter .shapeA) = .no ∧
    conduct (room l) (room l).start (askAfter .shapeB) = .yes := by
  rw [answers, answers]
  exact ⟨rfl, rfl⟩

/-! The general transfer problem. An arrow licenses moving a particular
attribution of understanding between roles. No arrow follows from being
inside someone's body merely by the definition of an implementation. -/

variable {A M : Type}

inductive Path (edge : A → A → Prop) : A → A → Prop where
  | stay (x : A) : Path edge x x
  | via {x y z : A} : edge x y → Path edge y z → Path edge x z

def Respects (edge : A → A → Prop) (u : A → Prop) :=
  ∀ x y, edge x y → u x → u y

def Suffices (runs : M → Prop) (eligible : M → A → Prop) (u : A → Prop) :=
  ∀ m, runs m → ∃ x, eligible m x ∧ u x

def Refutes (edge : A → A → Prop) (speaker : A)
    (runs : M → Prop) (eligible : M → A → Prop) :=
  ∀ u, Respects edge u → ¬ u speaker → ¬ Suffices runs eligible u

theorem along {edge : A → A → Prop} {u : A → Prop} {x y : A}
    (law : Respects edge u) (steps : Path edge x y) : u x → u y :=
  Logic.Paths.forward ((Logic.Paths.from_head Path.rec).mp steps) law

/-- The denial refutes a universal sufficiency thesis just when *some*
implementation forces *every* eligible subject to transfer to the speaker.
The converse builds the largest admissible interpretation avoiding him. -/
theorem transfer_iff (edge : A → A → Prop) (speaker : A)
    (runs : M → Prop) (eligible : M → A → Prop) :
    Refutes edge speaker runs eligible ↔
      ∃ m, runs m ∧ ∀ x, eligible m x → Path edge x speaker := by
  constructor
  · intro blocked
    apply Classical.byContradiction
    intro no
    let u := fun x => ¬ Path edge x speaker
    have law : Respects edge u := fun _ _ e h rest => h (.via e rest)
    apply blocked u law (fun h => h (.stay speaker))
    intro m run
    apply Classical.byContradiction
    intro missing
    exact no ⟨m, run, fun x hx =>
      Classical.byContradiction fun stuck => missing ⟨x, hx, stuck⟩⟩
  · rintro ⟨m, run, paths⟩ u law denial thesis
    obtain ⟨x, hx, yes⟩ := thesis m run
    exact denial (along law (paths x hx) yes)

inductive Role where | speaker | system | process | guest
  deriving DecidableEq

/-- Whose understanding is claimed? -/
def Whole : Layout → Role → Prop
  | .ledger, x => x = .system
  | .memorized, x => x = .process

def Created (l : Layout) (x : Role) := Whole l x ∨ x = .guest

/-- The first switch licenses preserving understanding on memorization.
The second passes understanding from the internal process to the speaker. -/
def License (preserve inheritMind : Bool) (x y : Role) :=
  (preserve = true ∧ x = .system ∧ y = .process) ∨
  (inheritMind = true ∧ x = .process ∧ y = .speaker)

def External (l : Layout) := Runs l ∧ l = .ledger

def understandsSystems (x : Role) := x = .system ∨ x = .process

theorem systems_reply (preserve : Bool) :
    Respects (License preserve false) understandsSystems ∧
    ¬ understandsSystems .speaker ∧ Suffices Runs Whole understandsSystems := by
  refine ⟨?_, (by intro h; rcases h with h | h <;> cases h), ?_⟩
  · rintro _ _ (⟨_, rfl, rfl⟩ | ⟨bad, _⟩) _
    · exact Or.inr rfl
    · cases bad
  · intro l _
    cases l
    · exact ⟨.system, rfl, Or.inl rfl⟩
    · exact ⟨.process, rfl, Or.inr rfl⟩

/-- For the external room itself, both steps are indispensable relative
to these two licenses. -/
theorem external_iff (p i : Bool) :
    Refutes (License p i) .speaker External Whole ↔ p = true ∧ i = true := by
  constructor
  · intro blocked
    constructor
    · cases p with
      | true => rfl
      | false =>
        exfalso
        let onlyRoom : Role → Prop := fun x => x = .system
        have law : Respects (License false i) onlyRoom := by
          rintro _ _ (⟨bad, _⟩ | ⟨_, rfl, rfl⟩) u
          · cases bad
          · cases u
        apply blocked onlyRoom law (by intro h; cases h)
        rintro l ⟨_, rfl⟩
        exact ⟨.system, rfl, rfl⟩
    · cases i with
      | true => rfl
      | false =>
        obtain ⟨law, denial, good⟩ := systems_reply p
        exact False.elim (blocked _ law denial (fun l h => good l h.1))
  · rintro ⟨hp, hi⟩
    apply (transfer_iff _ _ _ _).mpr
    refine ⟨.ledger, ⟨both_run _, rfl⟩, ?_⟩
    intro x hx
    change x = .system at hx
    subst x
    exact .via (y := .process) (Or.inl ⟨hp, rfl, rfl⟩)
      (.via (y := .speaker) (Or.inr ⟨hi, rfl, rfl⟩) (.stay _))

/-- One internalized implementation already defeats the universal
claim. Its understanding need not be inherited from the external room. -/
theorem universal_iff (p i : Bool) :
    Refutes (License p i) .speaker Runs Whole ↔ i = true := by
  constructor
  · intro blocked
    cases i with
    | true => rfl
    | false =>
      obtain ⟨law, denial, good⟩ := systems_reply p
      exact False.elim (blocked _ law denial good)
  · intro hi
    apply (transfer_iff _ _ _ _).mpr
    refine ⟨.memorized, both_run _, ?_⟩
    intro x hx
    change x = .process at hx
    subst x
    exact .via (y := .speaker) (Or.inr ⟨hi, rfl, rfl⟩) (.stay _)

/-- A distinct possible bearer of understanding defeats this inference
even when both transfers for the system are granted. -/
theorem virtual_reply :
    Refutes (License true true) .speaker Runs Whole ∧
    ¬ Refutes (License true true) .speaker Runs Created := by
  refine ⟨(universal_iff _ _).mpr rfl, ?_⟩
  intro blocked
  let guest : Role → Prop := fun x => x = .guest
  have law : Respects (License true true) guest := by
    rintro _ _ (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) u <;> cases u
  exact blocked guest law (by intro h; cases h)
    (fun _ _ => ⟨.guest, Or.inr rfl, rfl⟩)

inductive Resource where | human | paper

def uses : Role → Resource → Prop
  | .system, _ => True
  | _, r => r = .human

def Contained (x y : Role) := ∀ r, uses x r → uses y r

theorem resources :
    Contained .speaker .system ∧ ¬ Contained .system .speaker ∧
    Contained .process .speaker ∧ Contained .speaker .process ∧
    understandsSystems .process ∧ ¬ understandsSystems .speaker :=
  ⟨fun _ _ => True.intro, (fun subset => by cases subset .paper True.intro),
   fun _ h => h, fun _ h => h, Or.inr rfl, (systems_reply true).2.1⟩

/-- Extending inheritance to *all* roles using only this human, including
any virtual subject, rules out the virtual reply. -/
theorem blanket_inheritance : Refutes Contained .speaker Runs Created := by
  apply (transfer_iff _ _ _ _).mpr
  refine ⟨.memorized, both_run _, ?_⟩
  intro x hx
  have sub : Contained x .speaker := by
    change x = .process ∨ x = .guest at hx
    rcases hx with rfl | rfl <;> exact fun _ h => h
  exact .via sub (.stay _)

/-- No adaptive test of the verified script can read off a role's mental
status across all the assignments allowed by the weaker principles. -/
theorem no_conversation_test :
    ¬ ∃ t : Test Bool, ∀ u, Respects (License true false) u → ¬ u .speaker →
      (conduct (room .ledger) (room .ledger).start t = true ↔ u .system) := by
  rintro ⟨t, verdict⟩
  obtain ⟨law, denial, _⟩ := systems_reply true
  have yes := (verdict understandsSystems law denial).mpr (Or.inl rfl)
  exact (verdict (fun _ => False) (fun _ _ _ h => h) (fun h => h)).mp yes

/-- On a stronger reading the person himself must understand whenever
he implements the entire script. No inheritance premise remains. -/
def PersonAsBearer : Layout → Role → Prop
  | .ledger, x => x = .system
  | .memorized, x => x = .speaker

theorem direct_reading :
    Refutes (License false false) .speaker Runs PersonAsBearer ∧
    ¬ Refutes (License false false) .speaker Runs Whole := by
  constructor
  · apply (transfer_iff _ _ _ _).mpr
    refine ⟨.memorized, both_run _, ?_⟩
    intro x hx
    change x = .speaker at hx
    subst x
    exact .stay _
  · exact fun h => Bool.false_ne_true ((universal_iff false false).mp h)

end Reconstruction

end Philosophy.Arguments.ChineseRoom
end
