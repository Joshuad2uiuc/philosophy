module

public import Init

/-!
# Quantifier ranges, names and identity

Shapiro and Kouri Kissel, SEP *Classical Logic* §4, motivate the ordinary
assignment clauses. Gratzl, Pavlović and Nolt, *Free Logic* §§2.1, 2.3,
motivate two different treatments of names. Manzano and Aranda, *Many-Sorted
Logic* §§1.4, 6.1, motivate restricting variables by predicates on a common
carrier and translating the restrictions into the object language.

Foundation at the project pin provides Tarski structures, term valuation
and formula evaluation in Foundation/FirstOrder/Tarski/Basic.lean. This
independent fragment uses just constants and binary relations to compare
range restrictions with partial denotation. No bridge to Foundation is assumed.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Quantifiers

/-- Slot zero names the innermost binder. Unbound slots read the initial assignment. -/
inductive Term (C : Type) where
  | slot (i : Nat)
  | name (c : C)

inductive Formula (S C R : Type) where
  | atom (r : R) (t u : Term C)
  | equal (t u : Term C)
  | neg (f : Formula S C R)
  | conj (f g : Formula S C R)
  | imp (f g : Formula S C R)
  | all (s : S) (f : Formula S C R)
  | ex (s : S) (f : Formula S C R)

/-- A carrier value may represent a missing denotation. The identity and
relation clauses determine which values can figure in true atoms. -/
structure Model (S C R A : Type) where
  range : S → A → Prop
  name : C → A
  rel : R → A → A → Prop
  same : A → A → Prop

variable {S C R A : Type}

def push (x : A) (ρ : Nat → A) : Nat → A
  | 0 => x
  | i + 1 => ρ i

def value (m : Model S C R A) (ρ : Nat → A) : Term C → A
  | .slot i => ρ i
  | .name c => m.name c

def holds (m : Model S C R A) (ρ : Nat → A) : Formula S C R → Prop
  | .atom r t u => m.rel r (value m ρ t) (value m ρ u)
  | .equal t u => m.same (value m ρ t) (value m ρ u)
  | .neg f => ¬ holds m ρ f
  | .conj f g => holds m ρ f ∧ holds m ρ g
  | .imp f g => holds m ρ f → holds m ρ g
  | .all s f => ∀ x, m.range s x → holds m (push x ρ) f
  | .ex s f => ∃ x, m.range s x ∧ holds m (push x ρ) f

/-- Liberal quantifier sorts. Ranges can overlap. Nonemptiness is a separate
condition so that its role in existential import can be tested. -/
def sorted (q : S → A → Prop) (n : C → A) (r : R → A → A → Prop) : Model S C R A :=
  ⟨q, n, r, Eq⟩

/-- Evaluating with an assignment already supplies an inhabitant of A. -/
def ordinary (n : C → A) (r : R → A → A → Prop) : Model Unit C R A :=
  sorted (fun _ _ => True) n r

/-- A common adviser versus possibly different advisers for different students. -/
def common (r : R) : Formula Unit C R :=
  .ex () (.all () (.atom r (.slot 0) (.slot 1)))

def individual (s t : S) (r : R) : Formula S C R :=
  .all s (.ex t (.atom r (.slot 1) (.slot 0)))

theorem share (n : C → A) (rel : R → A → A → Prop) (ρ : Nat → A) (r : R) :
    holds (ordinary n rel) ρ (.imp (common r) (individual () () r)) := by
  rintro ⟨y, hy, h⟩ x hx
  exact ⟨y, hy, h x hx⟩

/-- When each of two people advises only themselves, there is no common adviser. -/
theorem separate :
    let m := ordinary (fun _ : Unit => false) (fun _ : Unit => @Eq Bool)
    let ρ := fun _ : Nat => false
    holds m ρ (individual () () ()) ∧ ¬ holds m ρ (common ()) := by
  constructor
  · exact fun x _ => ⟨x, trivial, rfl⟩
  · rintro ⟨y, _, h⟩
    have hf : false = y := h false trivial
    have ht : true = y := h true trivial
    exact Bool.false_ne_true (hf.trans ht.symm)

/-- If this student passes, everyone passes. Use a counterinstance if
available and otherwise take any student. Passing is the diagonal of r. -/
theorem pivotal (n : C → A) (rel : R → A → A → Prop) (ρ : Nat → A) (r : R) :
    let passes : Formula Unit C R := .atom r (.slot 0) (.slot 0)
    holds (ordinary n rel) ρ (.ex () (.imp passes (.all () passes))) := by
  by_cases h : ∃ x, ¬ rel r x x
  · obtain ⟨x, hx⟩ := h
    exact ⟨x, trivial, fun p => False.elim (hx p)⟩
  · exact ⟨ρ 0, trivial, fun _ x _ => Classical.byContradiction fun hx => h ⟨x, hx⟩⟩

/-- Positive free logic with an outer carrier. Even a name outside the
inner domain has a value for atomic predication and equality. -/
def positive (inner : A → Prop) (n : C → A) (r : R → A → A → Prop) : Model Unit C R A :=
  sorted (fun _ => inner) n r

/-- Lift atomic relations strictly. Missing terms make the atom false. -/
def strict (r : A → A → Prop) : Option A → Option A → Prop
  | some a, some b => r a b
  | _, _ => False

/-- Negative free logic. Each quantified slot receives an actual object.
Unbound slots can represent partial assignments by taking the value none. -/
def negative (n : C → Option A) (r : R → A → A → Prop) : Model Unit C R (Option A) :=
  ⟨fun _ t => t.isSome = true, n, fun i => strict (r i), strict Eq⟩

/-- Semantic instantiation. Evaluate the body with the value of c in the
new slot. This avoids textual substitution and variable capture. -/
def instantiates (m : Model Unit C R A) (ρ : Nat → A) (c : C) : Prop :=
  ∀ f, holds m ρ (.all () f) → holds m (push (m.name c) ρ) f

theorem inRange (m : Model Unit C R A) (ρ : Nat → A) (c : C)
    (hc : m.range () (m.name c)) : instantiates m ρ c :=
  fun _ h => h (m.name c) hc

/-- An outer name is self-identical. Instead test the universal claim
that each inner object differs from this name. -/
theorem positiveRule (inner : A → Prop) (n : C → A) (r : R → A → A → Prop)
    (ρ : Nat → A) (c : C) :
    instantiates (positive inner n r) ρ c ↔ inner (n c) := by
  refine ⟨fun h => Classical.byContradiction fun hn => ?_, inRange (positive inner n r) ρ c⟩
  apply h (.neg (.equal (.slot 0) (.name c))) _ rfl
  intro x hx he
  exact hn (Eq.mp (congrArg inner he) hx)

/-- Here the test body can just be self-identity. -/
theorem negativeRule (n : C → Option A) (r : R → A → A → Prop)
    (ρ : Nat → Option A) (c : C) :
    instantiates (negative n r) ρ c ↔ (n c).isSome = true := by
  refine ⟨fun h => ?_, inRange (negative n r) ρ c⟩
  have he : strict Eq (n c) (n c) := h (.equal (.slot 0) (.slot 0)) (by
    rintro (_ | x) hx
    · contradiction
    · exact rfl)
  cases hval : n c with
  | none => rw [hval] at he; exact False.elim he
  | some x => rfl

/-- Both interpretations quantify over a single inhabitant. They disagree
on the empty name's identity even though both deny it a quantified witness. -/
theorem emptyName :
    let p := positive (· = false) (fun _ : Unit => true) (fun _ : Unit => @Eq Bool)
    let m := negative (fun _ : Unit => (none : Option Unit)) (fun _ : Unit => @Eq Unit)
    let self : Formula Unit Unit Unit := .equal (.name ()) (.name ())
    let existsName : Formula Unit Unit Unit := .ex () (.equal (.slot 0) (.name ()))
    holds p (fun _ => false) self ∧ ¬ holds m (fun _ => some ()) self ∧
      ¬ holds p (fun _ => false) existsName ∧ ¬ holds m (fun _ => some ()) existsName := by
  refine ⟨rfl, fun h => h, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact Bool.false_ne_true (Eq.trans (Eq.symm hx) he)
  · rintro ⟨(_ | x), _, he⟩ <;> exact he

/-- Use the first argument of a fresh binary symbol as a unary sort test. -/
def enrich (q : S → A → Prop) (r : R → A → A → Prop) : Sum S R → A → A → Prop
  | .inl s => fun x _ => q s x
  | .inr i => r i

def relativize : Formula S C R → Formula Unit C (Sum S R)
  | .atom r t u => .atom (.inr r) t u
  | .equal t u => .equal t u
  | .neg f => .neg (relativize f)
  | .conj f g => .conj (relativize f) (relativize g)
  | .imp f g => .imp (relativize f) (relativize g)
  | .all s f => .all () (.imp (.atom (.inl s) (.slot 0) (.slot 0)) (relativize f))
  | .ex s f => .ex () (.conj (.atom (.inl s) (.slot 0) (.slot 0)) (relativize f))

/-- Across arbitrary nesting, use implication for universal guards and
conjunction for existential guards. Both models interpret names alike. -/
theorem relativize_correct (q : S → A → Prop) (n : C → A) (r : R → A → A → Prop)
    (ρ : Nat → A) (f : Formula S C R) :
    holds (ordinary n (enrich q r)) ρ (relativize f) ↔ holds (sorted q n r) ρ f := by
  induction f generalizing ρ with
  | atom i t u => cases t <;> cases u <;> rfl
  | equal t u => cases t <;> cases u <;> rfl
  | neg | conj | imp => simp [relativize, holds, *]
  | all s f ih =>
    exact ⟨fun h x hx => (ih _).mp (h x trivial hx),
      fun h x _ hx => (ih _).mpr (h x hx)⟩
  | ex s f ih =>
    constructor
    · rintro ⟨x, _, hx, h⟩
      exact ⟨x, hx, (ih _).mp h⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, trivial, hx, (ih _).mpr h⟩

/-- Erasing just the adviser guard lets a student count themselves as
their own adviser. Both original sorts have members. -/
theorem eraseGuard :
    let m := sorted (fun s x : Bool => x = s) (fun _ : Unit => false) (fun _ : Unit => @Eq Bool)
    let loose := sorted (fun s x : Bool => s = true ∨ x = s)
      (fun _ : Unit => false) (fun _ : Unit => @Eq Bool)
    let f := individual false true ()
    holds loose (fun _ => false) f ∧ ¬ holds m (fun _ => false) f := by
  refine ⟨fun x _ => ⟨x, Or.inl rfl, rfl⟩, fun h => ?_⟩
  obtain ⟨y, hy, he⟩ := h false rfl
  exact Bool.false_ne_true (Eq.trans he hy)

end Philosophy.Logic.Studies.Quantifiers
