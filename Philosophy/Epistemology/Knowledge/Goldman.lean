module

public import Philosophy.Epistemology.Knowledge.Clark

/-!
# Alvin Goldman (1967), A Causal Theory of Knowing

Two fragments of the paper, pp. 357–358 and 367–369. Each displayed path
starts from a candidate fact that would suffice for the conclusion. Its
truth, independent warrant, source and actual use are separate questions.

"Every route used" is Goldman's reading of Clark in the office example.
"One appropriate connection" here concerns these simple inferences. It
does not define causation in general or require present evidence for memory.
-/

@[expose] public section
namespace Philosophy.Epistemology.Knowledge.Goldman

open Philosophy.Arguments.Gettier.Reconstruction

/-- The logical step is checked. Transmission from the indicated source
is an empirical input, distinct from possessing good evidence. -/
structure Path (p : Prop) where
  chain : Clark.Chain
  step : chain.immediate → p
  used : Prop
  warranted : Prop
  transmitted : Prop

variable {p : Prop} {I : Type}

def Path.Connects (r : Path p) : Prop :=
  r.chain.immediate ∧ r.transmitted ∧ r.used ∧ r.warranted

def belief (r : I → Path p) : Gettier.Belief :=
  ⟨p, ∃ i, (r i).used, ∃ i, (r i).used ∧ (r i).warranted⟩

def EveryGround (r : I → Path p) : Prop :=
  (belief r).JTB ∧ ∀ i, (r i).used → (r i).chain.Full

/-- A rival reading of "the grounds". Ask for a complete, warranted
route with true grounds rather than checking all the routes Smith uses. -/
def SomeGround (r : I → Path p) : Prop :=
  ∃ i, (r i).used ∧ (r i).warranted ∧ Clark.Revised (belief r) (r i).chain

theorem every_some {r : I → Path p} (h : EveryGround r) : SomeGround r := by
  obtain ⟨i, used, warrant⟩ := h.1.2.2
  exact ⟨i, used, warrant, h.1, h.2 i used⟩

def Connected (r : I → Path p) : Prop := ∃ i, (r i).Connects

theorem every_iff (r : I → Path p) :
    EveryGround r ↔ (∃ i, (r i).used) ∧
      ∀ i, (r i).used → Clark.Revised (belief r) (r i).chain := by
  constructor
  · exact fun ⟨h, all⟩ => ⟨h.2.1, fun i use => ⟨h, all i use⟩⟩
  · rintro ⟨⟨i, use⟩, all⟩
    exact ⟨(all i use).1, fun j used => (all j used).2⟩

theorem connected_jtb {r : I → Path p} (h : Connected r) : (belief r).JTB := by
  obtain ⟨i, fact, _, use, warrant⟩ := h
  exact ⟨(r i).step fact, ⟨i, use⟩, ⟨i, use, warrant⟩⟩

namespace Barcelona

inductive Way where
  | ride | letter

/-- Only the two displayed channels are open. The letter case assumes
a warranted inference from a genuine postmark on a letter from Brown.
The original observations alone carry no information about his city. -/
def paths (ride posted warrant rely : Prop) (i : Way) : Path (Ford.disj .barcelona Ford.actual) :=
  match i with
  | .ride =>
    ⟨Clark.car, Or.inl, ride ∧ (Gettier.conclusion .barcelona).accepted,
      (Gettier.conclusion .barcelona).justified, Ford.actual.ride = .ownedFord⟩
  | .letter =>
    ⟨⟨Ford.actual.brown = .barcelona, []⟩, Or.inr, rely, warrant, posted⟩

/-- The only remaining candidate after Clark's diagnosis is the location.
Connection here requires genuine transmission, warrant and uptake. -/
theorem letter_iff (ride posted warrant rely : Prop) :
    Connected (paths ride posted warrant rely) ↔ posted ∧ warrant ∧ rely := by
  constructor
  · rintro ⟨i,h⟩
    cases i with
    | ride => exact (Clark.rental.2.1 h.1).elim
    | letter => exact ⟨h.2.1, h.2.2.2, h.2.2.1⟩
  · exact fun ⟨sent,good,used⟩ =>
      ⟨.letter, Gettier.case_ii.trueDisjunct, sent, used, good⟩

/-- Brown is actually in Barcelona independently of the letter. -/
theorem jtb_iff (ride posted warrant rely : Prop) :
    (belief (paths ride posted warrant rely)).JTB ↔ ride ∨ (warrant ∧ rely) := by
  constructor
  · rintro ⟨_, _, i, use, good⟩
    cases i with
    | ride => exact .inl use.1
    | letter => exact .inr ⟨good, use⟩
  · rintro (use | ⟨good, use⟩)
    · have adopted : (paths ride posted warrant rely .ride).used :=
        ⟨use, Clark.rental.1.2.1⟩
      exact ⟨Clark.rental.1.1, ⟨.ride, adopted⟩, ⟨.ride, adopted, Clark.rental.1.2.2⟩⟩
    · exact ⟨Clark.rental.1.1, ⟨.letter, use⟩, ⟨.letter, use, good⟩⟩

/-- A forged but persuasive postmark can yield a true immediate ground.
Goldman asks the further question of where it came from. -/
theorem some_iff (ride posted warrant rely : Prop) :
    SomeGround (paths ride posted warrant rely) ↔ warrant ∧ rely := by
  constructor
  · rintro ⟨i, use, good, _, full⟩
    cases i with
    | ride => exact (Clark.rental.2.1 full.1).elim
    | letter => exact ⟨good, use⟩
  · rintro ⟨good, use⟩
    exact ⟨.letter, use, good, (jtb_iff ..).mpr (.inr ⟨good, use⟩),
        Gettier.case_ii.trueDisjunct, by simp [paths]⟩

theorem all_iff (ride posted warrant rely : Prop) :
    EveryGround (paths ride posted warrant rely) ↔ warrant ∧ rely ∧ ¬ ride := by
  constructor
  · intro h
    obtain ⟨good, use⟩ := (some_iff ..).mp (every_some h)
    exact ⟨good, use, fun a => Clark.rental.2.1 (h.2 .ride ⟨a, Clark.rental.1.2.1⟩).1⟩
  · rintro ⟨good, use, off⟩
    refine ⟨(jtb_iff ..).mpr (.inr ⟨good, use⟩), ?_⟩
    intro i used
    cases i with
    | ride => exact (off used.1).elim
    | letter => exact ⟨Gettier.case_ii.trueDisjunct, by simp [paths]⟩

theorem original :
    (belief (paths True False False False)).JTB ∧ ¬ Connected (paths True False False False) :=
  ⟨⟨Clark.rental.1.1, ⟨.ride, trivial, Clark.rental.1.2.1⟩,
      ⟨.ride, ⟨trivial, Clark.rental.1.2.1⟩, Clark.rental.1.2.2⟩⟩,
    fun h => ((letter_iff _ _ _ _).mp h).1⟩

/-- Compare p. 358 with an unused letter. The postmark alone cannot
alter the causal history of Smith's inference from the car. -/
theorem use_matters :
    ¬ Connected (paths True True True False) ∧ Connected (paths False True True True) :=
  ⟨fun h => ((letter_iff _ _ _ _).mp h).2.2, (letter_iff _ _ _ _).mpr ⟨trivial, trivial, trivial⟩⟩

/-- Two controls on the letter example. A convincing counterfeit can
justify a true belief by accident. Genuine transmission alone need not
justify the inference, e.g. if the reader has an undefeated defeater. -/
theorem apparent_letter :
    (belief (paths False False True True)).JTB ∧
    ¬ Connected (paths False False True True) ∧
    ¬ Connected (paths False True False True) :=
  ⟨⟨Or.inr Gettier.case_ii.trueDisjunct, ⟨.letter, trivial⟩, ⟨.letter, trivial, trivial⟩⟩,
    fun h => ((letter_iff _ _ _ _).mp h).1,
    fun h => ((letter_iff _ _ _ _).mp h).2.1⟩

end Barcelona

namespace Office

/-!
Keith Lehrer's example as given in Goldman, pp. 367–369, Fig. 5.
Use the same two employees in all comparisons. Jones owns a Ford.
Brown only appears to own one. Both work in Smith's office.
-/
inductive Person where
  | jones | brown
open Person

def owns (i : Person) : Prop := i = jones
def employed (i : Person) : Prop := i = jones ∨ i = brown
def someone : Prop := ∃ i, owns i ∧ employed i

/-- The two conjuncts enter independently. Perception or testimony
about each premise must actually originate in the corresponding fact. -/
structure Sources where
  ownership : Person → Prop
  employment : Person → Prop

def reliableJones : Sources := ⟨(· = jones), employed⟩

/-- Smith has prima facie warrant in both cases. A report about a car
and a report about employment must concern the same person. -/
def paths (s : Sources) (uses : Person → Prop) (i : Person) : Path someone :=
  ⟨⟨owns i ∧ employed i, [owns i, employed i]⟩, fun both => ⟨i, both⟩,
    uses i, True, s.ownership i ∧ s.employment i⟩

/-- Either employee supplies an accepted, warranted inference. Jones
makes the conclusion true even if Smith relies only on Brown. -/
theorem jtb_iff (s : Sources) (uses : Person → Prop) :
    (belief (paths s uses)).JTB ↔ uses jones ∨ uses brown := by
  constructor
  · rintro ⟨_, ⟨i, use⟩, _⟩
    cases i with
    | jones => exact .inl use
    | brown => exact .inr use
  · rintro (h | h)
    · exact ⟨⟨jones, rfl, Or.inl rfl⟩, ⟨jones, h⟩, ⟨jones, h, trivial⟩⟩
    · exact ⟨⟨jones, rfl, Or.inl rfl⟩, ⟨brown, h⟩, ⟨brown, h, trivial⟩⟩

theorem connection_iff (s : Sources) (uses : Person → Prop) :
    Connected (paths s uses) ↔ uses jones ∧ s.ownership jones ∧ s.employment jones := by
  constructor
  · rintro ⟨i, ⟨hi, _⟩, origins, used, _⟩
    change i = jones at hi
    subst i
    exact ⟨used, origins⟩
  · rintro ⟨used, origins⟩
    exact ⟨jones, ⟨rfl, Or.inl rfl⟩, origins, used, trivial⟩

theorem full_iff (s : Sources) (uses : Person → Prop) :
    EveryGround (paths s uses) ↔ uses jones ∧ ¬ uses brown := by
  rw [every_iff]
  constructor
  · rintro ⟨⟨i, used⟩, check⟩
    have no : ¬ uses brown := fun h => Person.noConfusion (check brown h).2.1.1
    cases i with
    | jones => exact ⟨used, no⟩
    | brown => exact (no used).elim
  · rintro ⟨good, bad⟩
    refine ⟨⟨jones, good⟩, ?_⟩
    intro i use
    cases i with
    | brown => exact (bad use).elim
    | jones =>
      exact ⟨⟨⟨jones, rfl, Or.inl rfl⟩, ⟨jones, good⟩, ⟨jones, good, trivial⟩⟩,
        by simp [paths, Clark.Chain.Full, owns, employed]⟩

/-- One complete true route in this office needs just the use of Jones. -/
theorem some_iff (s : Sources) (uses : Person → Prop) :
    SomeGround (paths s uses) ↔ uses jones := by
  constructor
  · rintro ⟨i, use, _, _, ⟨owner, _⟩, _⟩
    change i = jones at owner
    exact owner ▸ use
  · intro use
    exact ⟨jones, use, trivial, ⟨⟨jones, rfl, Or.inl rfl⟩,
      ⟨jones, use⟩, ⟨jones, use, trivial⟩⟩,
      by simp [paths, Clark.Chain.Full, owns, employed]⟩

/-- When does that rival reading agree with the causal test? -/
theorem agreement (s : Sources) (uses : Person → Prop) :
    (SomeGround (paths s uses) ↔ Connected (paths s uses)) ↔
      (uses jones → s.ownership jones ∧ s.employment jones) := by
  rw [some_iff, connection_iff]
  exact ⟨fun h u => (h.mp u).2, fun h => ⟨fun u => ⟨u, h u⟩, And.left⟩⟩

def both (_ : Person) : Prop := True

/-- A counterexample to the necessity of truth throughout *every*
used path, conditional on accepting Goldman's sufficient path. -/
theorem two_grounds :
    Connected (paths reliableJones both) ∧ ¬ EveryGround (paths reliableJones both) :=
  ⟨(connection_iff _ _).mpr ⟨trivial, rfl, Or.inl rfl⟩,
   fun all => ((full_iff _ _).mp all).2 trivial⟩

/-- What changes when Smith learns the true facts about Jones by accident?
Keep the true grounds and their use. Sever the source of one report. -/
theorem broken_source :
    let s : Sources := ⟨fun _ => False, employed⟩
    EveryGround (paths s owns) ∧ ¬ Connected (paths s owns) := by
  intro s
  exact ⟨(full_iff _ _).mpr ⟨rfl, fun h => Person.noConfusion h⟩,
    fun h => ((connection_iff _ _).mp h).2.1⟩

end Office

end Philosophy.Epistemology.Knowledge.Goldman
