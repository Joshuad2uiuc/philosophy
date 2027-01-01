module

public import Init

@[expose] public section
namespace Philosophy.Logic.Studies.Mally

/-!
# What turns a fact into a duty?

Gert-Jan Lokhorst, Stefania Centrone and Pierluigi Minari, *Mally’s Deontic
Logic*, SEP, [§2](https://plato.stanford.edu/entries/mally-deontic/#MallFormLang),
[§3](https://plato.stanford.edu/entries/mally-deontic/#MallAxio),
[§6](https://plato.stanford.edu/entries/mally-deontic/#MengCrit) and
[§10.2](https://plato.stanford.edu/entries/mally-deontic/#AlteDeonPrin).

Read propositions as predicates and the five laws as schemata true at
each world. Following §3.4 we use a constant U in IV. The first proof
follows the entry's derivation of Menger's result. The repair uses
Centrone's choice of RI′ with U translated as truth. Our comparison
tests these conditions on operators. It does not prove equivalence of
proof systems.
-/

abbrev Claim (W : Type) := W → Prop
abbrev Duty (W : Type) := Claim W → Claim W

variable {W : Type} {o : Duty W} {u : Claim W}

/-- Mally's definition of A f B. The antecedent is evaluated here. -/
def requirement (o : Duty W) (a b : Claim W) (x : W) := a x → o b x

def I (o : Duty W) := ∀ (a b c : Claim W) x,
  (requirement o a b x ∧ (b x → c x)) → requirement o a c x

def II (o : Duty W) := ∀ (a b c : Claim W) x,
  (requirement o a b x ∧ requirement o a c x) → requirement o a (fun y => b y ∧ c y) x

def III (o : Duty W) := ∀ (a b : Claim W) x,
  requirement o a b x ↔ o (fun y => a y → b y) x

def IV (o : Duty W) (u : Claim W) := ∀ x, o u x

def V (o : Duty W) (u : Claim W) := ∀ x, ¬ requirement o u (fun y => ¬ u y) x

/-- A true consequent makes U → p hold here, so I transfers the duty in IV. -/
theorem fact_to_duty (inheritance : I o) (base : IV o u) (p : Claim W) (x : W) :
    p x → o p x :=
  fun hp => inheritance (o u) u p x ⟨fun h => h, fun _ => hp⟩ (base x)

/-- If an unfulfilled duty p were possible, p → ¬U would hold there.
I would then force precisely the requirement prohibited by V. -/
theorem duty_to_double_negation (inheritance : I o) (ban : V o u) (p : Claim W) (x : W) :
    o p x → ¬ ¬ p x :=
  fun ho hn => ban x (inheritance u p (fun y => ¬ u y) x
    ⟨fun _ => ho, fun hp => (hn hp).elim⟩)

/-- Only the return from double negation uses classical logic here. -/
theorem collapse (inheritance : I o) (base : IV o u) (ban : V o u) :
    ∀ (p : Claim W) x, p x ↔ o p x :=
  fun p x => ⟨fact_to_duty inheritance base p x,
    fun ho => Classical.byContradiction (duty_to_double_negation inheritance ban p x ho)⟩

/-- All five laws can hold together. The operator just repeats the facts. -/
theorem identity_model :
    let d : Duty W := fun p => p
    let t : Claim W := fun _ => True
    I d ∧ II d ∧ III d ∧ IV d t ∧ V d t :=
  ⟨fun _ _ _ _ h ha => h.2 (h.1 ha),
   fun _ _ _ _ h ha => ⟨h.1 ha, h.2 ha⟩,
   fun _ _ _ => Iff.rfl, fun _ => trivial, fun _ h => h trivial trivial⟩

/-- Semantic counterpart of RI′. The implication must hold everywhere
in this model. In the calculus the premise must be a theorem. -/
def globalRule (o : Duty W) := ∀ (a b c : Claim W), (∀ y, b y → c y) →
  ∀ x, requirement o a b x → requirement o a c x

def amended (o : Duty W) :=
  globalRule o ∧ II o ∧ IV o (fun _ => True) ∧ V o (fun _ => True)

/-- What if we retain III? When p is true, ¬p → !p holds vacuously.
III moves the conditional under the obligation. Then RI′ can use the
classically valid implication (¬p → p) → p. -/
theorem selection_forces (rule : globalRule o) (selection : III o) (p : Claim W) (x : W) :
    p x → o p x := by
  intro hp
  have h := (selection (fun y => ¬ p y) p x).mp (fun hn => (hn hp).elim)
  exact rule (fun _ => True) (fun y => ¬ p y → p y) p
    (fun _ f => Classical.byContradiction fun hn => hn (f hn)) x (fun _ => h) trivial

/-- In this interpretation of the amended laws, restoring selection
is exactly as strong as restoring the coincidence of duty and fact. -/
theorem selection_iff (h : amended o) :
    III o ↔ ∀ (p : Claim W) x, p x ↔ o p x := by
  obtain ⟨rule, combine, _, ban⟩ := h
  constructor
  · intro selection p x
    refine ⟨selection_forces rule selection p x, fun ho => ?_⟩
    apply Classical.byContradiction
    intro hn
    have neg := selection_forces rule selection (fun y => ¬ p y) x hn
    have both := combine (fun _ => True) p (fun y => ¬ p y) x ⟨fun _ => ho, fun _ => neg⟩
    exact ban x (rule (fun _ => True) (fun y => p y ∧ ¬ p y)
      (fun _ => ¬ True) (fun _ hc _ => hc.2 hc.1) x both)
  · intro eqv a b x
    exact ⟨fun f => (eqv (fun y => a y → b y) x).mp (fun ha => (eqv b x).mpr (f ha)),
      fun h' ha => (eqv b x).mp ((eqv (fun y => a y → b y) x).mpr h' ha)⟩

/-- Each standpoint supplies its own acceptable alternatives. -/
def ideal (r : W → W → Prop) (p : Claim W) (x : W) := ∀ y, r x y → p y

theorem serial_amended {r : W → W → Prop} (s : ∀ x, ∃ y, r x y) :
    amended (ideal r) := by
  refine ⟨fun _ _ _ h _ hb ha y hy => h y (hb ha y hy),
    fun _ _ _ _ h ha y hy => ⟨h.1 ha y hy, h.2 ha y hy⟩, fun _ _ _ => trivial, ?_⟩
  intro x h
  obtain ⟨y, hy⟩ := s x
  exact h trivial y hy trivial

/-- A book was due yesterday. The actual history is false for punctual
return. Only the history with a punctual return is acceptable. -/
def punctual (x : Bool) := x = true
def late (x : Bool) := ¬ punctual x
def library : Duty Bool := ideal (fun _ y => punctual y)

/-- On the missed deadline, punctual → late is materially true.
It fails in the acceptable history, so RI′ cannot impose lateness.
Likewise, punctual → !late holds vacuously here, but punctual → late
fails in the acceptable history, refuting III. -/
theorem overdue :
    amended library ∧ (late false ∧ ¬ library late false) ∧
      (library punctual false ∧ ¬ punctual false) ∧ ¬ I library ∧ ¬ III library := by
  have h : amended library := serial_amended (r := fun _ y => punctual y) (fun _ => ⟨true, rfl⟩)
  have missed : late false := fun h => Bool.noConfusion h
  have due : library punctual false := fun _ hy => hy
  have free : ¬ library late false := fun hl => hl true rfl rfl
  have vacuous : requirement library punctual late false := fun hp => (missed hp).elim
  exact ⟨h, ⟨missed, free⟩, ⟨due, missed⟩,
    fun law => free (law late punctual late false ⟨fun _ => due, fun _ => missed⟩ missed),
    fun sel => (sel punctual late false).mp vacuous true rfl rfl rfl⟩

end Philosophy.Logic.Studies.Mally
end
