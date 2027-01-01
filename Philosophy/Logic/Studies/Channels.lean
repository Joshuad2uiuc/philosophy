module

public import Std

/-!
# When does one observation carry information about another?

See Martinez and Sequoiah-Grayson, “Logic and Information”, §2.3 on channels,
connections and the two directions of translation. For classifications and
the satisfaction law see Barwise and Seligman, *Information Flow* (1997),
Definitions 4.1–4.2. We study two components with a common core and constraints
with a single type on either side.

An observed token in component A can tell us about a token in B. The claim
about that second token is evaluated in B, with its translated type evaluated
in the core. The parcel and sensor tables below are illustrations.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Channels

structure Classification where
  Token : Type
  Label : Type
  has : Token → Label → Prop

/-- Types travel to the core. Tokens project back to the component. -/
structure Infomorphism (A C : Classification) where
  lift : A.Label → C.Label
  project : C.Token → A.Token
  law : ∀ c a, A.has (project c) a ↔ C.has c (lift a)

def Constraint (A : Classification) (a b : A.Label) : Prop :=
  ∀ x, A.has x a → A.has x b

variable {A B C : Classification}

def Connected (f : Infomorphism A C) (g : Infomorphism B C) (x : A.Token) (y : B.Token) : Prop :=
  ∃ c, f.project c = x ∧ g.project c = y

/-- A constraint on the core applies to a particular pair via their connection. -/
theorem signal {f : Infomorphism A C} {g : Infomorphism B C}
    {x : A.Token} {y : B.Token} {a : A.Label} {b : B.Label}
    (rule : Constraint C (f.lift a) (g.lift b))
    (link : Connected f g x y) (observed : A.has x a) : B.has y b := by
  obtain ⟨c, rfl, rfl⟩ := link
  exact (g.law c b).mpr (rule c ((f.law c a).mp observed))

theorem constraint_iff (f : Infomorphism A C) (g : Infomorphism B C)
    (a : A.Label) (b : B.Label) :
    Constraint C (f.lift a) (g.lift b) ↔
      ∀ x y, Connected f g x y → A.has x a → B.has y b := by
  refine ⟨fun h _ _ => signal h, ?_⟩
  intro onPairs c obs
  exact (g.law c b).mp (onPairs _ _ ⟨c, rfl, rfl⟩ ((f.law c a).mpr obs))

theorem preserve (f : Infomorphism A C) {a b : A.Label} (rule : Constraint A a b) :
    Constraint C (f.lift a) (f.lift b) :=
  fun c h => (f.law c b).mp (rule _ ((f.law c a).mpr h))

/-- Every combination of component labels that occurs is represented in the core.
A representative can stand for many tokens with the same labels. -/
def Covers (f : Infomorphism A C) : Prop :=
  ∀ x, ∃ c, ∀ a, A.has x a ↔ A.has (f.project c) a

theorem reflect {f : Infomorphism A C} (covers : Covers f) {a b : A.Label}
    (rule : Constraint C (f.lift a) (f.lift b)) : Constraint A a b := by
  intro x obs
  obtain ⟨c, same⟩ := covers x
  exact (same b).mpr ((f.law c b).mpr (rule c ((f.law c a).mp ((same a).mp obs))))

namespace Parcels

/- Three scanner records correspond to three crates. Record 0 requires cold
storage, record 1 uses spare cold space, and record 2 goes to the regular bay.
Crate numbers are assigned in a different order from scanner records. -/
abbrev scans : Classification := ⟨Fin 3, Unit, fun s _ => s = 0⟩
abbrev crates : Classification := ⟨Fin 3, Unit, fun k _ => k ≠ 0⟩

inductive Route where
  | required | spare | regular
  deriving DecidableEq

open Route

def record : Route → Fin 3
  | required => 0
  | spare => 1
  | regular => 2

def crate : Route → Fin 3
  | required => 1
  | spare => 2
  | regular => 0

/-- The two labels in the routing log mean “cold requested” and “stored cold”. -/
inductive Field where
  | requested | stored

open Field

abbrev log : Classification := ⟨Route, Field, fun r a =>
  match a with
  | requested => r = required
  | stored => r ≠ regular⟩

def scanner : Infomorphism scans log where
  lift := fun _ => requested
  project := record
  law := by
    intro r _
    change record r = 0 ↔ r = required
    cases r <;> decide

def storage : Infomorphism crates log where
  lift := fun _ => stored
  project := crate
  law := by
    intro r _
    change crate r ≠ 0 ↔ r ≠ regular
    cases r <;> decide

theorem cooling : Constraint log (scanner.lift ()) (storage.lift ()) := by
  change ∀ r : Route, r = required → r ≠ regular
  rintro _ rfl
  exact nofun

/-- The matching crate is cold. Pairing by number instead gives a false
conclusion. A cold crate need not have a cold-storage request. -/
theorem matching_crates :
    Connected scanner storage 0 1 ∧ crates.has 1 () ∧
    ¬ Connected scanner storage 0 0 ∧ ¬ crates.has 0 () ∧
    Connected scanner storage 1 2 ∧ crates.has 2 () ∧ ¬ scans.has 1 () ∧
    ¬ Constraint log (storage.lift ()) (scanner.lift ()) := by
  have linked : Connected scanner storage 0 1 := ⟨required, rfl, rfl⟩
  have mismatch : ¬ crates.has 0 () := fun h => h rfl
  have spareCold : crates.has 2 () := by change (2 : Fin 3) ≠ 0; decide
  have noRequest : ¬ scans.has 1 () := by change (1 : Fin 3) ≠ 0; decide
  have overflow : Connected storage scanner 2 1 := ⟨spare, rfl, rfl⟩
  exact ⟨linked, signal cooling linked rfl, fun h => mismatch (signal cooling h rfl),
    mismatch, ⟨spare, rfl, rfl⟩, spareCold, noRequest,
    fun h => noRequest (signal h overflow spareCold)⟩

end Parcels

namespace Sensors

/- A calibration exercise tests a quiet sensor and a genuine alarm. A jammed
sensor can also sound an alarm. The two genuine alarms happen on different
shifts, a distinction absent from our two labels. -/
inductive Reading where
  | quiet | hotDay | hotNight | jammed
  deriving DecidableEq

inductive Label where
  | alarm | high

open Reading Label

def observed (r : Reading) : Label → Prop
  | alarm => r ≠ quiet
  | high => r = hotDay ∨ r = hotNight

abbrev field : Classification := ⟨Reading, Label, observed⟩

/-- The test bench inherits the labels of the sampled readings. -/
abbrev bench {I : Type} (sample : I → Reading) : Classification :=
  ⟨I, Label, fun i => observed (sample i)⟩

def check {I : Type} (sample : I → Reading) : Infomorphism field (bench sample) where
  lift := id
  project := sample
  law := fun _ _ => Iff.rfl

def first : Bool → Reading
  | false => quiet
  | true => hotDay

def extended : Option Bool → Reading
  | some b => first b
  | none => jammed

/-- The first bench actually sounds an alarm. It misses the counterexample
to the rule that an alarm indicates high temperature. -/
theorem missing_fault :
    (bench first).has true alarm ∧ Constraint (bench first) alarm high ∧
    field.has jammed alarm ∧ ¬ field.has jammed high ∧
    ¬ Constraint field alarm high ∧ ¬ Covers (check first) := by
  have rule : Constraint (bench first) alarm high := by
    change ∀ b : Bool, observed (first b) alarm → observed (first b) high
    intro b
    cases b <;> simp [first, observed]
  have counter : ¬ Constraint field alarm high := by
    intro h
    have bad : observed jammed high := h jammed nofun
    simp [observed] at bad
  exact ⟨nofun, rule, nofun, by simp [observed], counter,
    fun covers => counter (reflect covers rule)⟩

/-- Including the jam covers every combination of labels without a night test.
Every two-label constraint can now be checked in either direction. -/
theorem sufficient_sample :
    Covers (check extended) ∧
    (∀ i, extended i ≠ hotNight) ∧
    ¬ Constraint (bench extended) alarm high ∧
    (∀ a b, Constraint (bench extended) a b ↔ Constraint field a b) := by
  have covers : Covers (check extended) := by
    change ∀ x : Reading, ∃ i, ∀ a, observed x a ↔ observed (extended i) a
    intro x
    cases x with
    | quiet => exact ⟨some false, fun _ => Iff.rfl⟩
    | hotDay => exact ⟨some true, fun _ => Iff.rfl⟩
    | jammed => exact ⟨none, fun _ => Iff.rfl⟩
    | hotNight =>
      refine ⟨some true, ?_⟩
      intro a
      cases a <;> simp [observed, extended, first]
  have both : ∀ a b, Constraint (bench extended) a b ↔ Constraint field a b :=
    fun a b => ⟨reflect covers (a := a) (b := b), preserve (check extended)⟩
  refine ⟨covers, ?_, fun h => missing_fault.2.2.2.2.1 ((both _ _).mp h), both⟩
  rintro (_ | (_ | _)) <;> decide

end Sensors

end Philosophy.Logic.Studies.Channels
