module

public import Init

/-!
# Which predicates can a quantifier range over?

Väänänen's SEP *Second-order and Higher-order Logic* §§3, 9.1, 12 motivates
this shallow interpretation. Individuals have type A. Monadic second-order
quantification ranges over selected predicates on A. Third-order tests
can take those predicates as arguments. Use nonempty A for the standard
setting. The examples including a designated point already supply one.

Foundation/SecondOrder/Tarski/Basic.lean at the project pin has a
second-order Tarski structure and an evaluator with a designated family
of sets. We work independently at the semantic level. An arbitrary family
here need not satisfy comprehension or choice. In particular, the small
family below is only a general model for the indicated monadic fragment.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.HigherOrder

/-- Membership in the family of admissible predicates. -/
abbrev Family (A : Type) := (A → Prop) → Prop

variable {A : Type}

def full : Family A := fun _ => True

def every (g : Family A) (body : (A → Prop) → Prop) : Prop :=
  ∀ p, g p → body p

def agrees (g : Family A) (a b : A) : Prop :=
  every g fun p => p a ↔ p b

/-- A single predicate picking out a is enough to test identity with a. -/
theorem singleton (g : Family A) (a b : A) (ha : g (fun x => a = x)) :
    agrees g a b ↔ a = b := by
  constructor
  · exact fun h => (h _ ha).mp rfl
  · rintro rfl p _
    exact Iff.rfl

theorem leibniz (a b : A) : agrees full a b ↔ a = b :=
  singleton full a b trivial

/-- Reachability in finitely many steps, including zero. -/
inductive Path (r : A → A → Prop) (a : A) : A → Prop where
  | start : Path r a a
  | step {b c : A} : Path r a b → r b c → Path r a c

def closed (r : A → A → Prop) (p : A → Prop) : Prop :=
  ∀ x y, p x → r x y → p y

/-- The monadic formula says that b belongs to every admitted inductive
set containing a. It never mentions paths. -/
def follows (g : Family A) (r : A → A → Prop) (a b : A) : Prop :=
  every g fun p => p a → closed r p → p b

theorem propagate (g : Family A) (r : A → A → Prop) (a b : A)
    (h : Path r a b) : follows g r a b := by
  intro p _ ha hc
  induction h with
  | start => exact ha
  | step _ edge ih => exact hc _ _ ih edge

/-- To recover a path, it suffices that the reachable set itself is available. -/
theorem recover (g : Family A) (r : A → A → Prop) (a b : A)
    (ha : g (Path r a)) : follows g r a b ↔ Path r a b :=
  ⟨fun h => h _ ha .start (fun _ _ hx edge => .step hx edge), propagate g r a b⟩

theorem fullPaths (r : A → A → Prop) (a b : A) : follows full r a b ↔ Path r a b :=
  recover full r a b trivial

/-- The only edge starts at the dock and ends at the beach. -/
inductive Port where
  | dock | beach | island

def boat (a b : Port) : Prop := a = .dock ∧ b = .beach

def sparse : Family Port :=
  fun p => (∀ x, ¬ p x) ∨ (∀ x, p x) ∨ ∃ a, p = fun x => a = x

/-- The sparse family sees every distinction between ports. Its only
closed member containing the dock is the whole carrier. So it fails to
rule out the island, even with the edge relation unchanged. -/
theorem island :
    (∀ a b, agrees sparse a b ↔ a = b) ∧
    follows sparse boat .dock .island ∧ ¬ follows full boat .dock .island := by
  refine ⟨fun a b => singleton sparse a b (.inr (.inr ⟨a, rfl⟩)), ?_, ?_⟩
  · rintro p (empty | all | ⟨a, rfl⟩) hd hc
    · exact False.elim (empty _ hd)
    · exact all _
    · have hb : a = .beach := hc .dock .beach hd ⟨rfl, rfl⟩
      cases hd.symm.trans hb
  · intro h
    have bad := h (fun x => x ≠ .island) trivial (by intro he; cases he)
      (fun _ _ _ edge => by rw [edge.2]; intro he; cases he)
    exact bad rfl

/-- The only third-order tests allowed here evaluate a candidate predicate
at a designated individual. All predicates on A are candidates. -/
def evaluations : Family (A → Prop) :=
  fun t => ∃ x : A, t = fun p => p x

/-- Extensionality turns pointwise equivalence into equality in Lean.
Consequently no additional third-order predicate can tell the candidates apart. -/
theorem pointTests (p q : A → Prop) : agrees evaluations p q ↔ agrees full p q := by
  rw [leibniz]
  constructor
  · exact fun h => funext fun x => propext (h _ ⟨x, rfl⟩)
  · rintro rfl t _
    exact Iff.rfl

end Philosophy.Logic.Studies.HigherOrder
