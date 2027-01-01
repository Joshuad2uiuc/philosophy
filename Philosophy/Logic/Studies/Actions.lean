module

public import Philosophy.Logic.Studies.Knowledge

/-!
# Who knows that a message was received?

Baltag, Moss and Solecki, *The Logic of Public Announcements, Common
Knowledge, and Private Suspicions* (1999), §2.2, and Baltag and Renne,
SEP *Dynamic Epistemic Logic*, §§3.1–3.3, motivate this product update.

As in the Knowledge module, a predicate singles out the live points.
Only live points are alternatives and we evaluate at a live actual point.
A product point records the old world and an event. Events have preconditions
but do not change atomic facts. Finite event sets suffice in the examples.
The general construction works without a size bound.

The box quantifies over alternatives. We read it as knowledge on equivalence
relations. In the completely private case the outsider's event relation
excludes the actual message, so the outsider's box expresses belief.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Actions

open Philosophy.Logic.Studies.Knowledge

variable {A W E U : Type}

structure Action (A W E : Type) where
  pre : E → Statement W
  sees : Network A E

/-- Test each precondition in the old domain. -/
def domain (m : Action A W E) (live : Claim W) : Claim (W × E) :=
  fun z => live z.1 ∧ m.pre z.2 live z.1

def links (r : Network A W) (m : Action A W E) : Network A (W × E) :=
  fun a z t => r a z.1 t.1 ∧ m.sees a z.2 t.2

theorem product_equivalence {r : Network A W} {m : Action A W E} {a : A}
    (worlds : Equivalence (r a)) (events : Equivalence (m.sees a)) :
    Equivalence (links r m a) :=
  ⟨fun _ => ⟨worlds.refl _, events.refl _⟩,
    fun h => ⟨worlds.symm h.1, events.symm h.2⟩,
    fun h k => ⟨worlds.trans h.1 k.1, events.trans h.2 k.2⟩⟩

/-- Postconditions allow arbitrary finite nesting of individual modalities. -/
inductive Formula (A W : Type) where
  | fact (p : Claim W)
  | neg (f : Formula A W)
  | conj (f g : Formula A W)
  | modal (a : A) (f : Formula A W)

/-- Project back to the original world to evaluate a fact. -/
def eval (r : Network A U) (world : U → W) (live : Claim U) : Formula A W → Claim U
  | .fact p => fun x => p (world x)
  | .neg f => fun x => ¬eval r world live f x
  | .conj f g => fun x => eval r world live f x ∧ eval r world live g x
  | .modal a f => knows r a live (eval r world live f)

def actionBox (r : Network A W) (m : Action A W E) (e : E) (f : Formula A W) : Statement W :=
  fun live x => m.pre e live x → eval (links r m) Prod.fst (domain m live) f (x, e)

/-! ## An event visible to everyone -/

def broadcast (news : Statement W) : Action A W Unit :=
  ⟨fun _ => news, fun _ _ _ => True⟩

theorem broadcast_eval (r : Network A W) (news : Statement W) (live : Claim W)
    (f : Formula A W) (x : W) :
    eval (links r (broadcast news)) Prod.fst (domain (broadcast (A := A) news) live) f (x, ()) ↔
      eval r id (restrict live news) f x := by
  induction f generalizing x with
  | fact => exact Iff.rfl
  | neg f ih => exact not_congr (ih x)
  | conj f g ih jh => exact and_congr (ih x) (jh x)
  | modal a f ih =>
    constructor
    · intro h y hy edge
      exact (ih y).mp (h (y, ()) hy ⟨edge, trivial⟩)
    · rintro h ⟨y, _⟩ hy edge
      exact (ih y).mpr (h y hy edge.1)

/-- One event implements public restriction, even for news about the
old information state. Both boxes are vacuous for an impossible event. -/
theorem public_restriction (r : Network A W) (news : Statement W) (live : Claim W)
    (f : Formula A W) (x : W) :
    (domain (broadcast (A := A) news) live (x, ()) ↔ restrict live news x) ∧
    (actionBox r (broadcast news) () f live x ↔
      after news (fun d => eval r id d f) live x) :=
  ⟨Iff.rfl, ⟨fun h pre => (broadcast_eval r news live f x).mp (h pre),
    fun h pre => (broadcast_eval r news live f x).mpr (h pre)⟩⟩

/-! ## Two initially uninformed agents

The actual message reports p. In the semi-private action, the outsider
also considers a truthful report of ¬p possible. In the completely private
action, the outsider is convinced that nothing informative happened.
The recipient can always distinguish the two events.
-/

namespace Message

inductive Agent where
  | reader | outsider

inductive Event where
  | report | other

open Agent Event

def initial : Network Agent W := fun _ _ _ => True
def allWorlds : Claim W := fun _ => True

def semi (p : Claim W) : Action Agent W Event where
  pre
    | report => fun _ => p
    | other => fun _ x => ¬p x
  sees
    | reader => Eq
    | outsider => fun _ _ => True

def secret (p : Claim W) : Action Agent W Event where
  pre
    | report => fun _ => p
    | other => fun _ _ => True
  sees
    | reader => Eq
    | outsider => fun _ e => e = other

/-- The same universal test is used for both attitudes. -/
def accepts (m : Action Agent W Event) (a : Agent) (q : Claim (W × Event)) :=
  knows (links initial m) a (domain m allWorlds) q

def informed (m : Action Agent W Event) (a : Agent) (p : Claim W) : Claim (W × Event) :=
  fun z => accepts m a (fun t => p t.1) z ∨ accepts m a (fun t => ¬p t.1) z

theorem semi_equivalence (p : Claim W) (a : Agent) :
    Equivalence (links initial (semi p) a) := by
  apply product_equivalence ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  cases a
  · exact ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩
  · exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

theorem secret_reader (p : Claim W) :
    Equivalence (links initial (secret p) reader) :=
  product_equivalence ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩

/-- Among live alternatives the outsider's belief relation is serial,
transitive and Euclidean. None of these conditions forces factivity. -/
theorem secret_belief (p : Claim W) :
    let edge := links initial (secret p) outsider
    let live := domain (secret p) allWorlds
    (∀ z, live z → ∃ t, live t ∧ edge z t) ∧
    (∀ z t u, edge z t → edge t u → edge z u) ∧
    (∀ z t u, edge z t → edge z u → edge t u) :=
  ⟨fun z _ => ⟨(z.1, other), ⟨trivial, trivial⟩, trivial, rfl⟩,
    fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

variable (p : Claim W) (x y : W)

theorem semi_informed (z : W × Event) : informed (semi p) reader p z := by
  rcases z with ⟨v, _ | _⟩
  · left
    rintro ⟨w, e⟩ hw ⟨_, eq⟩
    change report = e at eq
    subst e
    exact hw.2
  · right
    rintro ⟨w, e⟩ hw ⟨_, eq⟩
    change other = e at eq
    subst e
    exact hw.2

/-- The outsider knows that the reader knows whether p. This is weaker
than knowing that the reader knows p. -/
theorem semi_private (yes : p x) (no : ¬p y) :
    let m := semi p
    let z := (x, report)
    domain m allWorlds z ∧
    accepts m reader (fun t => p t.1) z ∧
    ¬informed m outsider p z ∧
    accepts m outsider (informed m reader p) z ∧
    ¬accepts m outsider (accepts m reader (fun t => p t.1)) z := by
  intro m z
  have actual : domain m allWorlds z := ⟨trivial, yes⟩
  have alt : domain m allWorlds (y, other) := ⟨trivial, no⟩
  refine ⟨actual, ?_, ?_, fun t _ _ => semi_informed p t, ?_⟩
  · exact (semi_informed p z).resolve_right
      (fun h => h z actual (semi_equivalence p reader |>.refl z) yes)
  · rintro (h | h)
    · exact no (h (y, other) alt ⟨trivial, trivial⟩)
    · exact h z actual ⟨trivial, trivial⟩ yes
  · intro h
    exact no (h (y, other) alt ⟨trivial, trivial⟩ (y, other) alt ⟨trivial, rfl⟩)

/-- At the dummy event the reader's information is exactly as before. -/
theorem dummy_ignorance (yes : p x) (no : ¬p y) (v : W) :
    ¬informed (secret p) reader p (v, other) := by
  rintro (h | h)
  · exact no (h (y, other) ⟨trivial, trivial⟩ ⟨trivial, rfl⟩)
  · exact h (x, other) ⟨trivial, trivial⟩ ⟨trivial, rfl⟩ yes

/-- The outsider overlooks the actual event. A live alternative witnesses
that the false belief in the reader's ignorance is nonvacuous. -/
theorem completely_private (yes : p x) (no : ¬p y) :
    let m := secret p
    let z := (x, report)
    domain m allWorlds z ∧
    accepts m reader (fun t => p t.1) z ∧
    ¬informed m outsider p z ∧
    accepts m outsider (fun t => ¬informed m reader p t) z ∧
    ¬accepts m outsider (informed m reader p) z ∧
    ¬links initial m outsider z z ∧
    (∃ t, domain m allWorlds t ∧ links initial m outsider z t) := by
  intro m z
  have actual : domain m allWorlds z := ⟨trivial, yes⟩
  have alt : domain m allWorlds (y, other) := ⟨trivial, trivial⟩
  have edge : links initial m outsider z (y, other) := ⟨trivial, rfl⟩
  refine ⟨actual, ?_, ?_, ?_, ?_, ?_, ⟨_, alt, edge⟩⟩
  · rintro ⟨v, e⟩ hv ⟨_, eq⟩
    change report = e at eq
    subst e
    exact hv.2
  · rintro (h | h)
    · exact no (h _ alt edge)
    · exact h (x, other) ⟨trivial, trivial⟩ ⟨trivial, rfl⟩ yes
  · rintro ⟨v, e⟩ _ ⟨_, eq⟩
    change e = other at eq
    subst e
    exact dummy_ignorance p x y yes no v
  · exact fun h => dummy_ignorance p x y yes no y (h _ alt edge)
  · exact fun h => Event.noConfusion h.2

end Message
end Philosophy.Logic.Studies.Actions
end
