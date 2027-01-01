module

public import Init

/-!
# What may an elimination extract?

This study tests a family of binary connectives with a single introduction rule
and a choice of projections. The inversion question follows Peter Schroeder-Heister,
*Proof-Theoretic Semantics*, §2.2.1, on Gentzen, Prawitz and Prior's tonk.
The second test follows Frank Pfenning, *Lecture Notes on Harmony* (2009), pp. L3.1–L3.2.
Local reduction removes an introduction followed immediately by a projection.
Local expansion recovers the inputs of the introduction from a compound assumption.

We use proof trees as data. The two criteria below are exact for this family.
They do not characterize all proposals for harmony or show strong normalization.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Harmony

inductive Side where
  | left
  | right

/-- The introduction requires all the indicated inputs. Each available
projection is a separate elimination rule. -/
structure Rules where
  needs : Side → Prop
  gives : Side → Prop

/-- Two distinct atoms suffice to test the rules at arbitrary nesting depth. -/
inductive Formula where
  | atom (name : Side)
  | join (a b : Formula)

open Formula

def component (a b : Formula) : Side → Formula
  | .left => a
  | .right => b

/-- A context specifies which assumptions can be reused. -/
inductive Derivation (r : Rules) (Γ : Formula → Prop) : Formula → Type where
  | assumeF {a} : Γ a → Derivation r Γ a
  | build {a b} : (∀ i, r.needs i → Derivation r Γ (component a b i)) →
      Derivation r Γ (join a b)
  | project {a b} (i : Side) : r.gives i → Derivation r Γ (join a b) →
      Derivation r Γ (component a b i)

/-- A neutral proof starts at an assumption and only projects. -/
inductive Neutral (r : Rules) (Γ : Formula → Prop) : Formula → Type where
  | assumeF {a} : Γ a → Neutral r Γ a
  | project {a b} (i : Side) : r.gives i → Neutral r Γ (join a b) →
      Neutral r Γ (component a b i)

/-- Normal proofs allow introductions above neutral proofs. No projection
has an introduction as its major premise. -/
inductive Normal (r : Rules) (Γ : Formula → Prop) : Formula → Type where
  | use {a} : Neutral r Γ a → Normal r Γ a
  | build {a b} : (∀ i, r.needs i → Normal r Γ (component a b i)) →
      Normal r Γ (join a b)

variable {r : Rules} {Γ : Formula → Prop} {a b : Formula}

/-- Either extend a projection chain, or take the corresponding input directly. -/
def reduce (safe : ∀ i, r.gives i → r.needs i) (i : Side) (hi : r.gives i)
    (d : Normal r Γ (join a b)) : Normal r Γ (component a b i) :=
  match d with
  | .use n => .use (.project i hi n)
  | .build inputs => inputs i (safe i hi)

/-- The reduction works inside larger derivations, even under another projection. -/
def normalize {a : Formula} (safe : ∀ i, r.gives i → r.needs i) (d : Derivation r Γ a) : Normal r Γ a :=
  match d with
  | .assumeF h => .use (.assumeF h)
  | .build parts => .build (fun i hi => normalize safe (parts i hi))
  | .project i h major => reduce safe i h (normalize safe major)

def Normalizes (rules : Rules) : Prop :=
  ∀ (context : Formula → Prop) p, Derivation rules context p → Nonempty (Normal rules context p)

/-- A property of assumptions that survives each legal projection also holds
of the endpoint of any neutral proof. -/
theorem neutral_invariant {test : Formula → Prop} (base : ∀ p, Γ p → test p)
    (step : ∀ x y i, r.gives i → test (join x y) → test (component x y i))
    (d : Neutral r Γ a) : test a := by
  induction d with
  | assumeF h => exact base _ h
  | project i h _ ih => exact step _ _ i h ih

def atomic (allowed : Side → Prop) : Formula → Prop
  | atom i => allowed i
  | join _ _ => False

/-- Normal derivation of an atom from atomic assumptions uses an available atom. -/
theorem atom_origin {allowed : Side → Prop} {i : Side}
    (d : Normal r (atomic allowed) (atom i)) : allowed i := by
  cases d with
  | use n =>
    exact neutral_invariant (test := atomic allowed) (fun _ h => h)
      (fun _ _ _ _ impossible => impossible.elim) n

theorem component_atom (i : Side) :
    component (atom .left) (atom .right) i = atom i := by cases i <;> rfl

/-- The converse uses distinct atoms and supplies exactly the required
assumptions. Any excess output would then yield an atom with no normal proof. -/
theorem normalization_criterion (rules : Rules) :
    Normalizes rules ↔ ∀ i, rules.gives i → rules.needs i := by
  constructor
  · intro h i hi
    have pair : Derivation rules (atomic rules.needs) (join (atom .left) (atom .right)) := by
      refine .build (fun j hj => ?_)
      rw [component_atom]
      exact .assumeF hj
    have out := Derivation.project i hi pair
    rw [component_atom] at out
    obtain ⟨d⟩ := h _ _ out
    exact atom_origin d
  · exact fun safe _ _ d => ⟨normalize safe d⟩

/-- Can eliminations alone recover every input for a fresh introduction?
The one assumption is the compound whose proof will later be supplied. -/
def Expands (rules : Rules) : Prop :=
  ∀ x y, Nonempty (∀ i, rules.needs i →
    Neutral rules (fun p => p = join x y) (component x y i))

theorem expansion_criterion (rules : Rules) :
    Expands rules ↔ ∀ i, rules.needs i → rules.gives i := by
  constructor
  · intro h i hi
    obtain ⟨extract⟩ := h (atom .left) (atom .right)
    have n := extract i hi
    rw [component_atom] at n
    let reachable : Formula → Prop
      | atom j => rules.gives j
      | join x y => x = atom .left ∧ y = atom .right
    apply neutral_invariant (test := reachable) _ _ n
    · rintro _ rfl
      exact ⟨rfl, rfl⟩
    · intro x y j hj hxy
      obtain ⟨rfl, rfl⟩ := hxy
      rw [component_atom]
      exact hj
  · exact fun enough _ _ => ⟨fun i h => .project i (enough i h) (.assumeF rfl)⟩

/-- Reconstruct a proof by projecting the required components of the given proof.
The criterion turns existence of suitable elimination chains into a direct recipe. -/
def expand (h : Expands r) (d : Derivation r Γ (join a b)) :
    Derivation r Γ (join a b) :=
  .build (fun i hi => .project i ((expansion_criterion r).mp h i hi) d)

def conjunction : Rules := ⟨fun _ => True, fun _ => True⟩

def tonk : Rules := ⟨fun i => i = .left, fun i => i = .right⟩

def leftOnly : Rules := ⟨fun _ => True, fun i => i = .left⟩

/-- Expanding a proof that already ends in introduction and normalizing
recovers the same normal tree as direct normalization. In particular each
component uses the original proof, even when its assumptions are reused. -/
theorem rebuild_introduction (safe : ∀ i, r.gives i → r.needs i) (h : Expands r)
    (inputs : ∀ i, r.needs i → Derivation r Γ (component a b i)) :
    normalize safe (expand h (.build inputs)) = normalize safe (.build inputs) := by
  rfl

/-- Both projections can return the original subproof, and together they
supply a new introduction from any proof of the pair. -/
theorem conjunction_harmony : Normalizes conjunction ∧ Expands conjunction :=
  ⟨(normalization_criterion _).mpr (fun _ h => h),
    (expansion_criterion _).mpr (fun _ h => h)⟩

/-- Prior's introduction from A alone followed by projection of B. -/
def runabout (d : Derivation tonk Γ a) (target : Formula) : Derivation tonk Γ target := by
  have pair : Derivation tonk Γ (join a target) := by
    refine .build (fun i h => ?_)
    change i = .left at h
    subst i
    exact d
  exact .project .right rfl pair

/-- The right atom now has a proof from the left alone. No normal proof of
the same sequent exists, however complex the attempted rearrangement. -/
theorem tonk_detour :
    Nonempty (Derivation tonk (atomic (· = .left)) (atom .right)) ∧
    ¬ Nonempty (Normal tonk (atomic (· = .left)) (atom .right)) := by
  refine ⟨⟨runabout (Γ := atomic (· = .left)) (a := atom .left) (.assumeF rfl) _⟩, ?_⟩
  rintro ⟨n⟩
  cases atom_origin n

/-- Removing only the second projection leaves every remaining detour
reducible but loses the ability to rebuild the compound. -/
theorem left_only_gap : Normalizes leftOnly ∧ ¬ Expands leftOnly := by
  refine ⟨(normalization_criterion _).mpr (fun _ _ => True.intro), ?_⟩
  intro h
  have bad : Side.right = Side.left := (expansion_criterion _).mp h .right True.intro
  cases bad

end Philosophy.Logic.Studies.Harmony
