module

public import Std
public import Philosophy.Logic.Relational

/-!
# Gettier — Justified true belief

Which possibilities must Smith rule out before a justified true conclusion counts as knowledge?
-/

@[expose] public section
namespace Philosophy.Arguments.Gettier

/-!
# Gettier's two arguments and Williamson's frame theorem

All worlds, propositions and accessibility relations in this file are ordinary
Lean types and functions. No epistemic operator gets its value from a table
of judgments about knowledge.
-/

namespace Reconstruction

abbrev Claim (W : Type) := W → Prop
abbrev Relation (W : Type) := W → W → Prop

variable {W O : Type} {p q : Claim W}

def Entails (p q : Claim W) : Prop := ∀ v, p v → q v

/-- Truth everywhere left open by a relation at a world. -/
def Box (r : Relation W) (w : W) (p : Claim W) : Prop :=
  Logic.Relational.box r p w

theorem box_mono {r : Relation W} {w : W} (hp : Box r w p)
    (step : Entails p q) : Box r w q :=
  Logic.Relational.box_mono hp step

/-! ## What a frame must allow

R gives epistemic possibilities, S the doxastic or evidential alternatives.
This section is independent of the choice of R and S. It concerns all
propositions, without a restriction to those an agent has thought of.
-/

def Gap (R S : Relation W) (w : W) : Prop :=
  ∃ q : Claim W, Box S w q ∧ q w ∧ ¬ Box R w q

def Traditional (R S : Relation W) (w : W) : Prop :=
  ∃ p q : Claim W, Box S w p ∧ ¬ p w ∧ Entails p q ∧ q w ∧ ¬ Box R w q

theorem gap_iff (R S : Relation W) (w : W) :
    Gap R S w ↔ ∃ v, R w v ∧ v ≠ w ∧ ¬ S w v := by
  constructor
  · rintro ⟨q, hq, h, hk⟩
    apply Classical.byContradiction
    intro absent
    apply hk
    intro v hv
    by_cases he : v = w
    · exact he.symm ▸ h
    · have hs : S w v := Classical.byContradiction (fun no => absent ⟨v, hv, he, no⟩)
      exact hq v hs
  · rintro ⟨v, hv, ne, out⟩
    refine ⟨fun x => S w x ∨ x = w, fun _ hx => .inl hx, .inr rfl, ?_⟩
    intro hk
    exact (hk v hv).elim out ne

theorem traditional_iff (R S : Relation W) (w : W) :
    Traditional R S w ↔ ¬ S w w ∧ Gap R S w := by
  constructor
  · rintro ⟨p, q, h, f, step, t, k⟩
    exact ⟨fun hww => f (h w hww), q, box_mono h step, t, k⟩
  · rintro ⟨outside, q, h, t, k⟩
    exact ⟨S w, q, fun _ hx => hx, outside, h, t, k⟩

/-! ## Evidence and explicitly adopted deductions

An observation fixes a class of alternatives. Normality selects among
them. Seriality rules out justifying everything from an empty class.
-/

structure Evidence (W O : Type) where
  signal : W → O
  normal : W → Prop
  available : ∀ w, ∃ v, signal v = signal w ∧ normal v

namespace Evidence
variable (m : Evidence W O)

def Same (w v : W) : Prop := m.signal v = m.signal w
def Favoured (w v : W) : Prop := m.Same w v ∧ m.normal v
def Supported (w : W) (p : Claim W) : Prop := Box m.Favoured w p
def Knows (w : W) (p : Claim W) : Prop := Box m.Same w p

theorem consistent (w : W) (h : m.Supported w p) :
    ¬ m.Supported w (fun v => ¬ p v) := by
  obtain ⟨v, hv⟩ := m.available w
  intro contra
  exact contra v hv (h v hv)

theorem factive (w : W) (h : m.Knows w p) : p w := h w rfl

theorem knowledge_supports (w : W) (h : m.Knows w p) :
    m.Supported w p := fun v hv => h v hv.1

theorem support_under_normality (w : W) (hw : m.normal w)
    (h : m.Supported w p) : p w := h w ⟨rfl, hw⟩

/-- Suspend the presumption of normality and let every matching world count. -/
def strict : Evidence W O where
  signal := m.signal
  normal := fun _ => True
  available := fun w => ⟨w, rfl, True.intro⟩

end Evidence

/-- A record of a single-premise chain. Each step carries the proof of
    its entailment and a separate policy for actually taking the step.
    Policies depend on the observed signal. -/
inductive Route (W O : Type) : Claim W → Type where
  | start {p : Claim W} (adopt : O → Prop) : Route W O p
  | infer {p q : Claim W} (prior : Route W O p)
      (step : Entails p q) (take : O → Prop) : Route W O q

namespace Route

def Takes : {p : Claim W} → Route W O p → O → Prop
  | _, .start adopt, o => adopt o
  | _, .infer d _ take, o => d.Takes o ∧ take o

def Warrant (m : Evidence W O) (w : W) : {p : Claim W} → Route W O p → Prop
  | p, .start _ => m.Supported w p
  | _, .infer d _ _ => d.Warrant m w

def TrueLemmas (w : W) : {p : Claim W} → Route W O p → Prop
  | _, .start _ => True
  | _, @Route.infer _ _ p _ d _ _ => p w ∧ d.TrueLemmas w

variable (d : Route W O p) (m : Evidence W O) (w : W)

def Believes : Prop := d.Takes (m.signal w)
def JB : Prop := d.Believes m w ∧ d.Warrant m w
def JTB : Prop := d.JB m w ∧ p w

/-- Hold this very method fixed when testing across nearby worlds. -/
def Safe (near : Relation W) : Prop :=
  ∀ v, near w v → d.Believes m v → p v

theorem warrants_support : d.Warrant m w → m.Supported w p := by
  induction d with
  | start _ => exact fun h => h
  | infer _ step _ ih => exact fun h => box_mono (ih h) step

theorem closes (h : d.JB m w) (step : Entails p q) (take : O → Prop)
    (drawn : take (m.signal w)) : (d.infer step take).JB m w :=
  ⟨⟨h.1, drawn⟩, h.2⟩

theorem without_acceptance (step : Entails p q) (take : O → Prop)
    (refused : ¬ take (m.signal w)) : ¬ (d.infer step take).Believes m w :=
  fun h => refused h.2

theorem same_method {v : W} (h : m.Same w v) :
    d.Believes m v ↔ d.Believes m w := by
  unfold Believes
  rw [show m.signal v = m.signal w from h]

theorem not_safe_if {near : Relation W} {v : W} (formed : d.Believes m w)
    (similar : near w v) (sameSignal : m.Same w v) (wrong : ¬ p v) :
    ¬ d.Safe m w near :=
  fun safe => wrong (safe v similar ((d.same_method m w sameSignal).mpr formed))

theorem safety_iff (formed : d.Believes m w) :
    d.Safe m w m.Same ↔ m.Knows w p := by
  constructor
  · exact fun safe v hv => safe v hv ((d.same_method m w hv).mpr formed)
  · exact fun known v hv _ => known v hv

theorem strict_restores (h : d.JB m.strict w) : m.Knows w p :=
  fun v hv => d.warrants_support m.strict w h.2 v ⟨hv, True.intro⟩

end Route

/-- Failure of the sufficiency direction for this particular knowledge test. -/
def Suffices (m : Evidence W O) (w : W) : Prop :=
  ∀ (p : Claim W) (d : Route W O p), d.JTB m w → m.Knows w p

theorem suffices_iff (m : Evidence W O) (w : W) :
    Suffices m w ↔ ∀ v, m.Same w v → v = w ∨ m.normal v := by
  constructor
  · intro enough v hv
    let q : Claim W := fun x => x = w ∨ m.normal x
    let d : Route W O q := .start (fun _ => True)
    have h : d.JTB m w :=
      ⟨⟨True.intro, fun _ hx => Or.inr hx.2⟩, Or.inl rfl⟩
    exact enough q d h v hv
  · intro bound p d h v hv
    rcases bound v hv with he | normal
    · exact he.symm ▸ h.2
    · exact d.warrants_support m w h.1.2 v ⟨hv, normal⟩

/-! ## Shared argument for the two narratives -/

/-- Data to check in each story, before drawing a verdict. -/
structure Pattern (m : Evidence W O) (w v : W) (prior : Route W O p)
    (take : O → Prop) (goal : Claim W) : Prop where
  grounded : prior.JB m w
  falsePremise : ¬ p w
  accepted : take (m.signal w)
  trueGoal : goal w
  unchanged : m.Same w v
  falseGoal : ¬ goal v

structure Verdict (m : Evidence W O) (w : W) (d : Route W O p) : Prop where
  jtb : d.JTB m w
  unknown : ¬ m.Knows w p
  falseLemma : ¬ d.TrueLemmas w
  failsSafety : ¬ d.Safe m w m.Same
  losesStrictWarrant : ¬ d.JB m.strict w
  defeatsSufficiency : ¬ Suffices m w
  traditionalFrame : Traditional m.Same m.Favoured w

theorem Pattern.verdict {m : Evidence W O} {w v : W} {d : Route W O p}
    {take : O → Prop} (caseData : Pattern m w v d take q) (step : Entails p q) :
    Verdict m w (d.infer step take) := by
  have formed := d.closes m w caseData.grounded step take caseData.accepted
  have jtb : (d.infer step take).JTB m w := ⟨formed, caseData.trueGoal⟩
  have unknown : ¬ m.Knows w q := fun h => caseData.falseGoal (h v caseData.unchanged)
  exact ⟨jtb, unknown, (fun h => caseData.falsePremise h.1),
    (d.infer step take).not_safe_if m w formed.1 caseData.unchanged
      caseData.unchanged caseData.falseGoal,
    (fun h => unknown ((d.infer step take).strict_restores m w h)),
    (fun h => unknown (h q (d.infer step take) jtb)),
    ⟨p, q, d.warrants_support m w caseData.grounded.2,
      caseData.falsePremise, step, caseData.trueGoal, unknown⟩⟩

/-! ## Case I. The appointment and the coins -/

namespace Job

inductive Person where
  | smith | jones | other (n : Nat)
  deriving DecidableEq

structure Report where
  nominee : Person
  countJones : Nat

structure World where
  report : Report
  winner : Person
  coins : Person → Nat

/-- Favour the appointment that was announced and a still accurate count. -/
def ordinary (w : World) : Prop :=
  w.winner = w.report.nominee ∧ w.coins .jones = w.report.countJones

def expected (o : Report) : World :=
  ⟨o, o.nominee, fun _ => o.countJones⟩

def evidence : Evidence World Report where
  signal := World.report
  normal := ordinary
  available := fun w => ⟨expected w.report, rfl, rfl, rfl⟩

def d (w : World) : Prop := w.winner = .jones ∧ w.coins .jones = 10
def e (w : World) : Prop := w.coins w.winner = 10

theorem d_to_e : Entails d e := by
  intro w h
  unfold e
  rw [h.1]
  exact h.2

def cues (o : Report) : Prop := o.nominee = .jones ∧ o.countJones = 10

theorem supports_iff (w : World) :
    evidence.Supported w d ↔ cues w.report := by
  constructor
  · intro h
    exact h (expected w.report) ⟨rfl, rfl, rfl⟩
  · intro h v hv
    have same : v.report = w.report := hv.1
    have regular : ordinary v := hv.2
    exact ⟨regular.1.trans ((congrArg Report.nominee same).trans h.1),
      regular.2.trans ((congrArg Report.countJones same).trans h.2)⟩

def start : Route World Report d := .start cues
def takeStep (_ : Report) : Prop := True
def reasoning : Route World Report e := start.infer d_to_e takeStep

theorem accepts (w : World) (h : cues w.report) : start.JB evidence w :=
  ⟨h, (supports_iff w).mpr h⟩

/-- The observed count of Jones's coins stays accurate throughout this family. -/
def scenario (who : Person) (smithCount : Nat) : World :=
  ⟨⟨.jones, 10⟩, who, fun x => if x = .smith then smithCount else 10⟩

def actual := scenario .smith 10
def miss := scenario .smith 9

theorem setup : Pattern evidence actual miss start takeStep e :=
  ⟨accepts actual ⟨rfl, rfl⟩, fun h => Person.noConfusion h.1, True.intro,
    rfl, rfl, by change ¬ (9 : Nat) = 10; decide⟩

theorem case_i : Verdict evidence actual reasoning := setup.verdict d_to_e

theorem unaware_of_own_count (n : Nat) :
    ¬ evidence.Supported actual (fun w => w.coins .smith = n) ∧
    ¬ evidence.Knows actual (fun w => w.coins .smith = n) := by
  have h : ¬ evidence.Supported actual (fun w => w.coins .smith = n) := by
    intro knows
    have absurdCount : n + 1 = n :=
      knows (scenario .jones (n + 1)) ⟨rfl, rfl, rfl⟩
    omega
  exact ⟨h, fun k => h (evidence.knowledge_supports actual k)⟩

theorem unaware_of_appointment :
    ¬ evidence.Supported actual (fun w => w.winner = .smith) := by
  intro h
  exact Person.noConfusion (h (scenario .jones 10) ⟨rfl, rfl, rfl⟩)

/-- The very same inference fails safety for any neighbourhood containing miss. -/
theorem not_safe_at (near : Relation World) (h : near actual miss) :
    ¬ reasoning.Safe evidence actual near :=
  reasoning.not_safe_if evidence actual case_i.jtb.1.1 h setup.unchanged setup.falseGoal

/-- Hold pockets and reports fixed. Allow a change of appointee between
    the two applicants under discussion, or no change at all. -/
def hiring (w v : World) : Prop :=
  evidence.Same w v ∧ v.coins = w.coins ∧
    (v.winner = w.winner ∨ v.winner = .jones ∨ v.winner = .smith)

theorem hiring_reflexive (w : World) : hiring w w := ⟨rfl, rfl, .inl rfl⟩

/-- Without changing Smith's inference, a narrower neighbourhood reverses
    the safety verdict. Jones could still have been hired. -/
theorem safe_with_false_lemma :
    reasoning.JTB evidence actual ∧ ¬ reasoning.TrueLemmas actual ∧
    reasoning.Safe evidence actual hiring ∧
    (∃ v, hiring actual v ∧ v.winner ≠ actual.winner ∧ reasoning.Believes evidence v) := by
  refine ⟨case_i.jtb, case_i.falseLemma, ?_, scenario .jones 10,
          ⟨rfl, rfl, .inr (.inl rfl)⟩, ?_, ⟨⟨rfl, rfl⟩, True.intro⟩⟩
  · intro v hv _
    unfold e
    rw [hv.2.1]
    rcases hv.2.2 with h | h | h <;> rw [h] <;> rfl
  · intro h
    exact Person.noConfusion h

/-- In a control situation Jones wins and Smith has nine coins. No false
    premise is used, yet just changing the appointment defeats the belief. -/
def control := scenario .jones 9

theorem true_lemma_but_unsafe :
    reasoning.JTB evidence control ∧ reasoning.TrueLemmas control ∧
    ¬ reasoning.Safe evidence control hiring ∧ ¬ evidence.Knows control e := by
  have took := start.closes evidence control (accepts control ⟨rfl, rfl⟩)
    d_to_e takeStep True.intro
  have h : hiring control miss := ⟨rfl, rfl, .inr (.inr rfl)⟩
  exact ⟨⟨took, rfl⟩, ⟨⟨rfl, rfl⟩, True.intro⟩,
    reasoning.not_safe_if evidence control took.1 h rfl setup.falseGoal,
    fun known => setup.falseGoal (known miss rfl)⟩

end Job

/-! ## Case II. The car and Brown's whereabouts -/

namespace Ford

inductive City where
  | boston | barcelona | brestLitovsk | elsewhere (n : Nat)
  deriving DecidableEq

inductive Ride where
  | ownedFord | rentedFord | borrowedFord | noFordOffer
  deriving DecidableEq

structure Signal where
  history : Bool
  fordOffered : Bool

structure World where
  pastFords : Bool
  ride : Ride
  ownsOtherFord : Bool
  brown : City

def observe (w : World) : Signal :=
  ⟨w.pastFords, decide (w.ride ≠ .noFordOffer)⟩

/-- Under the default, a habitual Ford owner is not offering a ride
    in a rental or borrowed Ford. The default can fail. -/
def ordinary (w : World) : Prop :=
  w.pastFords = true → w.ride = .ownedFord ∨ w.ride = .noFordOffer

def f (w : World) : Prop := w.ride = .ownedFord ∨ w.ownsOtherFord = true
def disj (c : City) (w : World) : Prop := f w ∨ w.brown = c

def cues (o : Signal) : Prop := o.history = true ∧ o.fordOffered = true

def representative (o : Signal) (c : City) : World :=
  ⟨o.history, if o.fordOffered then
    (if o.history then .ownedFord else .borrowedFord) else .noFordOffer, false, c⟩

theorem representative_facts (o : Signal) (c : City) :
    observe (representative o c) = o ∧ ordinary (representative o c) ∧
    (f (representative o c) ↔ cues o) := by
  cases o with
  | mk past ride =>
    cases past <;> cases ride <;> simp [observe, representative, ordinary, f, cues]

def evidence : Evidence World Signal where
  signal := observe
  normal := ordinary
  available := by
    intro w
    have h := representative_facts (observe w) .boston
    exact ⟨_, h.1, h.2.1⟩

theorem supports_iff (w : World) :
    evidence.Supported w f ↔ cues (observe w) := by
  constructor
  · intro h
    have facts := representative_facts (observe w) .boston
    exact facts.2.2.mp (h _ ⟨facts.1, facts.2.1⟩)
  · intro h v hv
    have sig : observe v = observe w := hv.1
    have look : cues (observe v) := sig.symm ▸ h
    have regular : ordinary v := hv.2
    rcases regular look.1 with owns | none
    · exact .inl owns
    · have visible := look.2
      simp [observe, none] at visible

theorem f_to_disj (c : City) : Entails f (disj c) := fun _ h => .inl h

/-- Retain exactly the three choices that Smith actually makes. -/
def picked (c : City) (_ : Signal) : Prop :=
  c = .boston ∨ c = .barcelona ∨ c = .brestLitovsk

def start : Route World Signal f := .start cues
def reasoning (c : City) : Route World Signal (disj c) :=
  start.infer (f_to_disj c) (picked c)

def rented (c : City) : World := ⟨true, .rentedFord, false, c⟩
def actual := rented .barcelona
def miss := rented .boston

theorem adopted (c : City) : start.JB evidence (rented c) :=
  ⟨⟨rfl, rfl⟩, (supports_iff _).mpr ⟨rfl, rfl⟩⟩

theorem no_ownership (c : City) : ¬ f (rented c) := by
  simp [f, rented]

theorem all_three :
    (reasoning .boston).JB evidence actual ∧
    (reasoning .barcelona).JB evidence actual ∧
    (reasoning .brestLitovsk).JB evidence actual :=
  ⟨start.closes evidence actual (adopted _) _ _ (.inl rfl),
    start.closes evidence actual (adopted _) _ _ (.inr (.inl rfl)),
    start.closes evidence actual (adopted _) _ _ (.inr (.inr rfl))⟩

theorem only_h (c : City) :
    (reasoning c).JTB evidence actual ↔ c = .barcelona := by
  constructor
  · intro h
    exact ((Or.resolve_left h.2 (no_ownership .barcelona)) : actual.brown = c).symm
  · rintro rfl
    exact ⟨all_three.2.1, .inr rfl⟩

theorem setup : Pattern evidence actual miss start (picked .barcelona) (disj .barcelona) :=
  ⟨adopted _, no_ownership _, .inr (.inl rfl), .inr rfl, rfl, by
    intro h
    exact City.noConfusion (h.resolve_left (no_ownership .boston))⟩

theorem case_ii : Verdict evidence actual (reasoning .barcelona) :=
  setup.verdict (f_to_disj .barcelona)

theorem not_safe_at (near : Relation World) (h : near actual miss) :
    ¬ (reasoning .barcelona).Safe evidence actual near :=
  (reasoning .barcelona).not_safe_if evidence actual case_ii.jtb.1.1 h
    setup.unchanged setup.falseGoal

theorem location_open (w : World) (c : City) :
    ∃ v, evidence.Favoured w v ∧ v.brown = c := by
  have h := representative_facts (observe w) c
  exact ⟨_, ⟨h.1, h.2.1⟩, rfl⟩

theorem other_city (c : City) : ∃ c' : City, c' ≠ c := by
  by_cases isBoston : c = .boston
  · exact ⟨.barcelona, by rw [isBoston]; decide⟩
  · exact ⟨.boston, Ne.symm isBoston⟩

/-- Every proposed location and its negation both lack evidential support.
    This holds even after restricting attention to normal alternatives. -/
theorem ignorant (w : World) (c : City) :
    ¬ evidence.Supported w (fun v => v.brown = c) ∧
    ¬ evidence.Supported w (fun v => v.brown ≠ c) := by
  obtain ⟨c', hne⟩ := other_city c
  obtain ⟨v, hv, here⟩ := location_open w c
  obtain ⟨u, hu, there⟩ := location_open w c'
  exact ⟨fun h => hne (there.symm.trans (h u hu)), fun h => h v hv here⟩

theorem disjunction_unknown (c : City) :
    ¬ evidence.Knows actual (disj c) := by
  obtain ⟨c', hne⟩ := other_city c
  intro h
  exact hne ((h (rented c') rfl).resolve_left (no_ownership c'))

/-- A true consequence about a fourth, unchosen place can be supported
    without the agent having taken the step that would yield the belief. -/
theorem no_automatic_acceptance (n : Nat) :
    let w := rented (.elsewhere n)
    start.JB evidence w ∧ disj (.elsewhere n) w ∧
    evidence.Supported w (disj (.elsewhere n)) ∧
    ¬ (reasoning (.elsewhere n)).Believes evidence w := by
  intro w
  have h : start.JB evidence w := adopted _
  refine ⟨h, .inr rfl, box_mono (start.warrants_support evidence w h.2) (f_to_disj _), ?_⟩
  exact start.without_acceptance evidence w _ _ (by simp [picked])

/-- Replacing the rental with Jones's own car changes the truth of the
    premise but leaves the two publicly visible cues unchanged. -/
theorem missed_distinction :
    ∃ v, evidence.Same actual v ∧ evidence.normal v ∧ f v ∧ ¬ f actual :=
  ⟨⟨true, .ownedFord, false, .barcelona⟩, rfl, (fun _ => .inl rfl),
    .inl rfl, no_ownership _⟩

end Ford

/-! ## What hinges on the analysis of knowledge?

An admissible range stays within the observation class and contains
every favoured alternative and the actual world. A route qualifies as
knowledge on this test if justifiedly taken and true throughout the range.
The original observations and deductions alone do not fix the range.
-/

namespace Access

structure Admissible (m : Evidence W O) (R : Relation W) : Prop where
  reflexive : ∀ w, R w w
  includes : ∀ w v, m.Favoured w v → R w v
  respects : ∀ w v, R w v → m.Same w v

def narrow (m : Evidence W O) (w v : W) : Prop := v = w ∨ m.Favoured w v

theorem narrow_ok (m : Evidence W O) : Admissible m (narrow m) := by
  refine ⟨fun _ => .inl rfl, fun _ _ hv => .inr hv, ?_⟩
  rintro w v (rfl | hv)
  · rfl
  · exact hv.1

theorem wide_ok (m : Evidence W O) : Admissible m m.Same :=
  ⟨fun _ => rfl, fun _ _ h => h.1, fun _ _ h => h⟩

def Knowledge (m : Evidence W O) (R : Relation W) (w : W) (d : Route W O p) : Prop :=
  d.JB m w ∧ Box R w p

variable {m : Evidence W O} {R : Relation W} {w : W} {d : Route W O p}

theorem necessary (a : Admissible m R) (k : Knowledge m R w d) : d.JTB m w :=
  ⟨k.1, k.2 w (a.reflexive w)⟩

theorem safety (a : Admissible m R) :
    Knowledge m R w d ↔ d.JB m w ∧ d.Safe m w R := by
  constructor
  · exact fun k => ⟨k.1, fun v hv _ => k.2 v hv⟩
  · rintro ⟨jb, safe⟩
    exact ⟨jb, fun v hv => safe v hv ((d.same_method m w (a.respects _ _ hv)).mpr jb.1)⟩

theorem narrow_iff : Knowledge m (narrow m) w d ↔ d.JTB m w := by
  constructor
  · exact necessary (narrow_ok m)
  · intro h
    refine ⟨h.1, ?_⟩
    rintro v (rfl | hv)
    · exact h.2
    · exact d.warrants_support m w h.1.2 v hv

/-- If a non-normal alternative besides actuality is kept in view,
    some possible route defeats sufficiency. The quantifier here ranges
    over all possible routes, not just Smith's actual deductions. -/
theorem all_routes_iff (m : Evidence W O) (R : Relation W) (w : W) :
    (∀ (p : Claim W) (d : Route W O p), d.JTB m w → Knowledge m R w d) ↔
      ∀ v, R w v → narrow m w v := by
  constructor
  · intro all v rv
    let d : Route W O (narrow m w) := .start (fun _ => True)
    have h : d.JTB m w :=
      ⟨⟨True.intro, fun _ hx => .inr hx⟩, .inl rfl⟩
    exact (all _ d h).2 v rv
  · intro le _ d h
    exact ⟨h.1, fun v hv => (narrow_iff.mpr h).2 v (le v hv)⟩

/-- Check both interpretations against exactly the same evidence and
    route. Rejecting the candidate sufficiency needs an additional judgment. -/
theorem compare (h : Verdict m w d) :
    Knowledge m (narrow m) w d ∧ ¬ Knowledge m m.Same w d :=
  ⟨narrow_iff.mpr h.jtb, fun k => h.unknown k.2⟩

theorem original_cases :
    (Knowledge Job.evidence (narrow Job.evidence) Job.actual Job.reasoning ∧
      ¬ Knowledge Job.evidence Job.evidence.Same Job.actual Job.reasoning) ∧
    (Knowledge Ford.evidence (narrow Ford.evidence) Ford.actual (Ford.reasoning .barcelona) ∧
      ¬ Knowledge Ford.evidence Ford.evidence.Same Ford.actual (Ford.reasoning .barcelona)) :=
  ⟨compare Job.case_i, compare Ford.case_ii⟩

/-! ### An intermediate externalist control

The full observation classes are very large. Here we prove how demanding
that choice is, and test a single alternative policy which can distinguish
good from bad occasions without changing Smith's acceptance policy.
-/

def reliable (m : Evidence W O) (w v : W) : Prop :=
  m.Same w v ∧ (m.normal w → m.normal v)

theorem reliable_ok (m : Evidence W O) : Admissible m (reliable m) :=
  ⟨fun _ => ⟨rfl, fun normal => normal⟩,
    fun _ _ h => ⟨h.1, fun _ => h.2⟩, fun _ _ h => h.1⟩

theorem reliable_iff :
    Knowledge m (reliable m) w d ↔ d.JB m w ∧ (m.normal w ∨ m.Knows w p) := by
  constructor
  · intro k
    by_cases normal : m.normal w
    · exact ⟨k.1, .inl normal⟩
    · exact ⟨k.1, .inr (fun v hv => k.2 v ⟨hv, fun hw => False.elim (normal hw)⟩)⟩
  · rintro ⟨jb, normal | known⟩
    · exact ⟨jb, fun v hv => d.warrants_support m w jb.2 v ⟨hv.1, hv.2 normal⟩⟩
    · exact ⟨jb, fun v hv => known v hv.1⟩

theorem broad_job (w : Job.World) : ¬ Job.evidence.Knows w Job.e := by
  intro h
  have fail : (0 : Nat) = 10 := h ⟨w.report, .smith, fun _ => 0⟩ rfl
  exact (by decide : ¬ (0 : Nat) = 10) fail

theorem broad_ford (w : Ford.World) (c : Ford.City) :
    ¬ Ford.evidence.Knows w (Ford.disj c) := by
  obtain ⟨elsewhere, ne⟩ := Ford.other_city c
  let replacement : Ford.Ride :=
    if w.ride = .noFordOffer then .noFordOffer else .rentedFord
  let v : Ford.World := ⟨w.pastFords, replacement, false, elsewhere⟩
  have same : Ford.evidence.Same w v := by
    change Ford.observe v = Ford.observe w
    by_cases offer : w.ride = .noFordOffer <;> simp [Ford.observe, v, replacement, offer]
  have no : ¬ Ford.f v := by
    by_cases offer : w.ride = .noFordOffer <;> simp [Ford.f, v, replacement, offer]
  exact fun h => ne ((h v same).resolve_left no)

theorem rejection :
    ¬ Knowledge Job.evidence (reliable Job.evidence) Job.actual Job.reasoning ∧
    ¬ Knowledge Ford.evidence (reliable Ford.evidence) Ford.actual (Ford.reasoning .barcelona) := by
  constructor
  · intro k
    have normal := (reliable_iff.mp k).2.resolve_right (broad_job _)
    exact Job.setup.falsePremise (Job.evidence.support_under_normality _ normal
      (Job.start.warrants_support _ _ Job.setup.grounded.2))
  · intro k
    have normal := (reliable_iff.mp k).2.resolve_right (broad_ford _ _)
    exact Ford.setup.falsePremise (Ford.evidence.support_under_normality _ normal
      (Ford.start.warrants_support _ _ Ford.setup.grounded.2))

theorem acceptance :
    (∃ v, Job.evidence.Same Job.actual v ∧
      Knowledge Job.evidence (reliable Job.evidence) v Job.reasoning) ∧
    (∃ v, Ford.evidence.Same Ford.actual v ∧
      Knowledge Ford.evidence (reliable Ford.evidence) v (Ford.reasoning .barcelona)) := by
  constructor
  · exact ⟨Job.control, rfl, reliable_iff.mpr
      ⟨Job.true_lemma_but_unsafe.1.1, .inl ⟨rfl, rfl⟩⟩⟩
  · let v : Ford.World := ⟨true, .ownedFord, false, .barcelona⟩
    have normal : Ford.evidence.normal v := fun _ => .inl rfl
    have takes : Ford.start.JB Ford.evidence v :=
      ⟨⟨rfl, rfl⟩, (Ford.supports_iff v).mpr ⟨rfl, rfl⟩⟩
    exact ⟨v, rfl, reliable_iff.mpr
      ⟨Ford.start.closes Ford.evidence v takes _ _ (.inr (.inl rfl)), .inl normal⟩⟩

end Access

/-! ### Relating the two constructions

Frame conditions give an opportunity to infer. They do not show that
Smith actually accepted a particular deduction. -/

namespace Bridge
variable {m : Evidence W O} {R : Relation W}

/-- Some route could realize the false-premise pattern. -/
def Realizable (m : Evidence W O) (R : Relation W) (w : W) : Prop :=
  ∃ (p q : Claim W) (d : Route W O p) (step : Entails p q) (take : O → Prop),
    d.JB m w ∧ ¬ p w ∧ (d.infer step take).JTB m w ∧
    ¬ Access.Knowledge m R w (d.infer step take)

theorem realizable_iff (m : Evidence W O) (R : Relation W) (w : W) :
    Realizable m R w ↔ Traditional R m.Favoured w := by
  constructor
  · rintro ⟨p, q, d, step, _, jb, f, jtb, lack⟩
    exact ⟨p, q, d.warrants_support m w jb.2, f, step, jtb.2,
      fun known => lack ⟨jtb.1, known⟩⟩
  · rintro ⟨p, q, supported, f, step, truth, lack⟩
    let d : Route W O p := .start (fun _ => True)
    have jb : d.JB m w := ⟨True.intro, supported⟩
    let take : O → Prop := fun _ => True
    exact ⟨p, q, d, step, take, jb, f,
      ⟨d.closes m w jb step take True.intro, truth⟩, fun k => lack k.2⟩

end Bridge

/-! ## Williamson's result for every appearance and reality frame

Pairs are ordered (real value, apparent value). The general argument
uses only that the diagonal uniquely minimizes distance. No arithmetic,
symmetry of distance, or triangle inequality is used at that stage.
-/

namespace Williamson

variable {E D : Type} [LE D]
variable {R : Relation (E × E)} {dist : E → E → D}

def Varies (R : Relation (E × E)) : Prop :=
  ∀ f, ∃ x, R (f, f) x ∧ x ≠ (f, f)

def Ordered (R : Relation (E × E)) (dist : E → E → D) : Prop :=
  ∀ e g f, dist e f ≤ dist g f ↔ ∀ x, R (e, f) x → R (g, f) x

structure Conditions (R : Relation (E × E)) (dist : E → E → D) : Prop where
  reflexive : ∀ w, R w w
  transparent : ∀ w v, R w v → v.2 = w.2
  minimum : ∀ f e, dist f f ≤ dist e f
  unique : ∀ e f, dist e f ≤ dist f f → e = f
  varies : Varies R
  ordered : Ordered R dist

/-- Doxastic alternatives equal epistemic alternatives in the matching good case. -/
def S (R : Relation (E × E)) (w : E × E) : Claim (E × E) := R (w.2, w.2)

/-- Internalist reading. The proposition can be known with these appearances. -/
def Internal (R : Relation (E × E)) (w : E × E) (p : Claim (E × E)) : Prop :=
  ∃ v, v.2 = w.2 ∧ Box R v p

namespace Conditions

theorem sub (h : Conditions R dist) (w v : E × E) (s : S R w v) : R w v :=
  (h.ordered w.2 w.1 w.2).mp (h.minimum w.2 w.1) v s

theorem serial (h : Conditions R dist) (w : E × E) : ∃ v, S R w v :=
  ⟨(w.2, w.2), h.reflexive _⟩

theorem knows_believes (h : Conditions R dist) (w : E × E) (p : Claim (E × E))
    (known : Box R w p) : Box (S R) w p :=
  fun v hv => known v (h.sub w v hv)

theorem internal_iff (h : Conditions R dist) (w : E × E) (p : Claim (E × E)) :
    Internal R w p ↔ Box (S R) w p := by
  constructor
  · rintro ⟨v, same, knows⟩
    have b := h.knows_believes v p knows
    change Box R (v.2, v.2) p at b
    rw [same] at b
    exact b
  · intro b
    exact ⟨(w.2, w.2), rfl, b⟩

theorem perfect_only (h : Conditions R dist) (w : E × E) (f : E) :
    Box R w (R (f, f)) ↔ w = (f, f) := by
  constructor
  · intro k
    have second : w.2 = f := h.transparent _ _ (k w (h.reflexive w))
    rcases w with ⟨e, g⟩
    change g = f at second
    subst g
    have first := h.unique e f ((h.ordered e f f).mpr k)
    rw [first]
  · rintro rfl
    exact fun _ h' => h'

/-- A world just beyond the good case's horizon is reachable in two steps. -/
theorem chain (h : Conditions R dist) (f : E) :
    ∃ g k, g ≠ f ∧ R (f, f) (g, f) ∧ R (g, f) (k, f) ∧ ¬ R (f, f) (k, f) := by
  obtain ⟨⟨g, u⟩, hg, distinct⟩ := h.varies f
  have appearing : u = f := h.transparent _ _ hg
  subst u
  have ne : g ≠ f := fun eq => distinct (Prod.ext eq rfl)
  apply Classical.byContradiction
  intro none
  have k : Box R (g, f) (R (f, f)) := by
    rintro ⟨b, t⟩ step
    have same : t = f := h.transparent _ _ step
    subst t
    exact Classical.byContradiction (fun outside => none ⟨g, b, ne, hg, step, outside⟩)
  exact distinct ((h.perfect_only (g, f) f).mp k)

theorem asymmetry (h : Conditions R dist) (f : E) :
    ∃ k, R (k, f) (f, f) ∧ ¬ R (f, f) (k, f) := by
  obtain ⟨_, k, _, _, _, outside⟩ := h.chain f
  exact ⟨k, h.sub (k, f) (f, f) (h.reflexive (f, f)), outside⟩

theorem contrast (h : Conditions R dist) (f : E) :
    ∃ k, Box (S R) (k, f) (R (f, f)) ∧
    Internal R (k, f) (R (f, f)) ∧ ¬ R (f, f) (k, f) := by
  obtain ⟨k, _, outside⟩ := h.asymmetry f
  have believes : Box (S R) (k, f) (R (f, f)) := fun _ hx => hx
  exact ⟨k, believes, (h.internal_iff _ _).mpr believes, outside⟩

end Conditions

/-- Interpret appearance as signal and the good-case horizon as normality. -/
def evidenceOf (h : Conditions R dist) : Evidence (E × E) E where
  signal := Prod.snd
  normal := fun v => R (v.2, v.2) v
  available := fun w => ⟨(w.2, w.2), rfl, h.reflexive _⟩

theorem favoured_eq (h : Conditions R dist) : (evidenceOf h).Favoured = S R := by
  funext w v
  apply propext
  change (v.2 = w.2 ∧ R (v.2, v.2) v) ↔ R (w.2, w.2) v
  constructor
  · rintro ⟨eq, hr⟩
    rw [eq] at hr
    exact hr
  · intro hr
    have eq : v.2 = w.2 := h.transparent (w.2, w.2) v hr
    exact ⟨eq, by rw [eq]; exact hr⟩

theorem admissible (h : Conditions R dist) : Access.Admissible (evidenceOf h) R := by
  refine ⟨h.reflexive, ?_, h.transparent⟩
  rw [favoured_eq h]
  exact h.sub

theorem route_iff (h : Conditions R dist) (w : E × E) :
    Bridge.Realizable (evidenceOf h) R w ↔ Traditional R (S R) w := by
  rw [Bridge.realizable_iff, favoured_eq h]

/-- The belief in the good case's epistemic horizon is justified and true
    at the intermediate world. All beliefs there are true. -/
structure Finding (R : Relation (E × E)) (f g : E) : Prop where
  different : g ≠ f
  accurate : ∀ p, Box (S R) (g, f) p → p (g, f)
  believes : Box (S R) (g, f) (R (f, f))
  justified : Internal R (g, f) (R (f, f))
  trueHere : R (f, f) (g, f)
  unknown : ¬ Box R (g, f) (R (f, f))
  noTraditional : ¬ Traditional R (S R) (g, f)
  positiveIntrospectionFails :
    Box R (f, f) (R (f, f)) ∧ ¬ Box R (f, f) (fun v => Box R v (R (f, f)))

theorem williamson (h : Conditions R dist) (f : E) :
    ∃ g, Finding R f g := by
  obtain ⟨g, k, ne, hg, hk, outside⟩ := h.chain f
  have belief : Box (S R) (g, f) (R (f, f)) := fun _ hx => hx
  have lack : ¬ Box R (g, f) (R (f, f)) := fun knows => outside (knows (k, f) hk)
  exact ⟨g, ne, (fun _ b => b (g, f) hg), belief, (h.internal_iff _ _).mpr belief,
    hg, lack, (fun traditional => ((traditional_iff ..).mp traditional).1 hg),
    (fun _ hx => hx), (fun kk => lack (kk (g, f) hg))⟩

/-! ### An unbounded model family exhibiting both sorts of case -/

namespace Margin

def delta (e f : Nat) := (e - f) + (f - e)
def reach (c : Nat) (w v : Nat × Nat) : Prop :=
  v.2 = w.2 ∧ delta v.1 v.2 ≤ delta w.1 w.2 + c

theorem metric (x y z : Nat) :
    (delta x y = 0 ↔ x = y) ∧ delta x y = delta y x ∧
      delta x z ≤ delta x y + delta y z := by
  unfold delta
  omega

theorem model (c : Nat) (pos : 0 < c) : Conditions (reach c) delta := by
  constructor
  · exact fun w => ⟨rfl, Nat.le_add_right _ _⟩
  · exact fun _ _ h => h.1
  · intro f e
    unfold delta
    omega
  · intro e f
    unfold delta
    omega
  · intro f
    refine ⟨(f + c, f), ⟨rfl, ?_⟩, ?_⟩
    · change delta (f + c) f ≤ delta f f + c
      unfold delta
      omega
    · intro eq
      have h : f + c = f := congrArg Prod.fst eq
      omega
  · intro e g f
    constructor
    · intro le v hv
      exact ⟨hv.1, Nat.le_trans hv.2 (Nat.add_le_add_right le c)⟩
    · intro incl
      let k := f + delta e f + c
      have eq : delta k f = delta e f + c := by
        unfold k delta
        omega
      have h : delta k f ≤ delta g f + c := (incl (k, f) ⟨rfl, Nat.le_of_eq eq⟩).2
      omega

/-- A false belief about the horizon licenses a disjunction true only
    through its second disjunct. At the next margin it is false. -/
theorem traditional (c : Nat) (pos : 0 < c) :
    let R := reach c
    let w := (2 * c, 0)
    let p := R (0, 0)
    let q := fun x => p x ∨ x = w
    Traditional R (S R) w ∧ Internal R w q ∧ ¬ Box (S R) w (fun x => x = w) ∧
      R w (3 * c, 0) ∧ ¬ q (3 * c, 0) := by
  intro R w p q
  have b : Box (S R) w p := fun _ hv => hv
  have bad : ¬ p w := by
    simp [p, w, R, reach, delta]
    omega
  have step : Entails p q := fun _ h => .inl h
  have near : R w (3 * c, 0) := by
    simp [R, reach, w, delta]
    omega
  have fails : ¬ q (3 * c, 0) := by
    simp [q, p, w, R, reach, delta]
    omega
  have notBelieved : ¬ Box (S R) w (fun x => x = w) := by
    intro h
    have eq : 0 = 2 * c := congrArg Prod.fst (h (0, 0) ((model c pos).reflexive (0, 0)))
    omega
  exact ⟨⟨p, q, b, bad, step, .inr rfl, (fun k => fails (k _ near))⟩,
    ((model c pos).internal_iff w q).mpr (box_mono b step), notBelieved, near, fails⟩

end Margin

/-! ### Three values suffice for a gap without any traditional case

Read Williamson's note 1 within an appearance class. Allowing cross-class
arrows would violate transparency in section 3.
-/

def discrete {A : Type} [DecidableEq A] (x y : A) : Nat := if x = y then 0 else 1

theorem discrete_metric {A : Type} [DecidableEq A] (x y z : A) :
    (discrete x y = 0 ↔ x = y) ∧ discrete x y = discrete y x ∧
      discrete x z ≤ discrete x y + discrete y z := by
  unfold discrete
  by_cases a : x = y
  · subst x
    simp
  · by_cases b : y = z
    · subst z
      simp [a, Ne.symm a]
    · simp [a, b, Ne.symm a]
      split <;> decide

namespace Three

inductive Value where
  | a | b | c
  deriving DecidableEq

def next : Value → Value
  | .a => .b
  | .b => .c
  | .c => .a

theorem different (f : Value) : next f ≠ f ∧ next (next f) ≠ f := by
  cases f <;> decide

def reach (w v : Value × Value) : Prop :=
  v.2 = w.2 ∧ (w.1 = w.2 → v.1 ≠ next w.2)

/-- Without the section 3 restriction, omitting only the three named
    arrows still permits a change in appearance. -/
def raw (w v : Value × Value) : Prop :=
  w.1 = w.2 → v ≠ (next w.2, w.2)

theorem reading :
    (¬ ∀ w v, raw w v → v.2 = w.2) ∧
    (∀ w v, reach w v ↔ v.2 = w.2 ∧ raw w v) := by
  constructor
  · intro claimed
    have h : raw (.a, .a) (.a, .b) := fun _ => by decide
    exact Value.noConfusion (claimed (.a, .a) (.a, .b) h)
  · intro w v
    constructor
    · exact fun h => ⟨h.1, fun eq pair => h.2 eq (congrArg Prod.fst pair)⟩
    · exact fun h => ⟨h.1, fun eq here => h.2 eq (Prod.ext here h.1)⟩

theorem model : Conditions reach discrete := by
  constructor
  · intro w
    exact ⟨rfl, fun eq => eq.symm ▸ Ne.symm (different w.2).1⟩
  · exact fun _ _ h => h.1
  · intro f e
    simp [discrete]
  · intro e f
    simp [discrete]
  · intro f
    exact ⟨(next (next f), f), ⟨rfl, fun _ => (different (next f)).1⟩,
       fun eq => (different f).2 (congrArg Prod.fst eq)⟩
  · intro e g f
    constructor
    · intro le v hv
      refine ⟨hv.1, ?_⟩
      intro eq
      change g = f at eq
      have ef : e = f := by simpa [discrete, eq] using le
      exact hv.2 ef
    · intro incl
      by_cases h : e = f
      · simp [discrete, h]
      · have hgf : g ≠ f := by
          intro gf
          have r := incl (next f, f) ⟨rfl, fun ef => False.elim (h ef)⟩
          exact r.2 gf rfl
        simp [discrete, h, hgf]

theorem nontraditional (f : Value) : ∃ g, Finding reach f g :=
  williamson model f

theorem excluded {w v : Value × Value} (same : v.2 = w.2) (out : ¬ S reach w v) :
    v.1 = next w.2 :=
  Classical.byContradiction (fun ne => out ⟨same, fun _ => ne⟩)

theorem never_traditional (w : Value × Value) : ¬ Traditional reach (S reach) w := by
  intro traditional
  obtain ⟨out, gap⟩ := (traditional_iff ..).mp traditional
  obtain ⟨v, hv, ne, outv⟩ := (gap_iff ..).mp gap
  exact ne (Prod.ext ((excluded hv.1 outv).trans (excluded rfl out).symm) hv.1)

end Three

/-! ### Sharp lower bounds on the number of parameter values -/

/-- The chains forced at a fixed appearance require three real values. -/
theorem three_needed (h : Conditions R dist) (f : E) :
    ∃ a b, [a, b, f].Nodup := by
  obtain ⟨g, k, ne, good, _, outside⟩ := h.chain f
  have kg : k ≠ g := by
    intro eq
    subst k
    exact outside good
  have kf : k ≠ f := by
    intro eq
    subst k
    exact outside (h.reflexive _)
  exact ⟨k, g, by simp [kg, kf, ne]⟩

/-- Two distinct members of the good horizon, plus two different
    values outside it. The latter are actuality and a falsifier. -/
theorem four_needed (h : Conditions R dist) (w : E × E)
    (traditional : Traditional R (S R) w) :
    ∃ a b, [a, w.1, b, w.2].Nodup := by
  rcases w with ⟨u, f⟩
  obtain ⟨outU, gap⟩ := (traditional_iff ..).mp traditional
  obtain ⟨⟨k, appearance⟩, accessible, ne, outK⟩ := (gap_iff ..).mp gap
  have same : appearance = f := h.transparent _ _ accessible
  subst appearance
  change ¬ R (f, f) (u, f) at outU
  change ¬ R (f, f) (k, f) at outK
  obtain ⟨⟨b, other⟩, hb, distinct⟩ := h.varies f
  have same : other = f := h.transparent _ _ hb
  subst other
  have ku : k ≠ u := fun eq => ne (Prod.ext eq rfl)
  have bf : b ≠ f := fun eq => distinct (Prod.ext eq rfl)
  have outside : ∀ x, ¬ R (f, f) (x, f) → x ≠ b ∧ x ≠ f := by
    intro x hx
    constructor
    · rintro rfl
      exact hx hb
    · rintro rfl
      exact hx (h.reflexive _)
  obtain ⟨kb, kf⟩ := outside k outK
  obtain ⟨ub, uf⟩ := outside u outU
  exact ⟨k, b, by simp [ku, bf, kb, kf, ub, uf]⟩

/-! A matching four-value model. At the good point the first bit of
    reality is known while the second is open. A mismatch opens both bits. -/
namespace Four

abbrev Value := Bool × Bool

def reach (w v : Value × Value) : Prop :=
  v.2 = w.2 ∧ (w.1 = w.2 → v.1.1 = w.2.1)

theorem flip_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

theorem model : Conditions reach discrete := by
  constructor
  · exact fun w => ⟨rfl, fun eq => congrArg Prod.fst eq⟩
  · exact fun _ _ h => h.1
  · intro f e
    simp [discrete]
  · intro e f
    simp [discrete]
  · intro f
    exact ⟨((f.1, !f.2), f), ⟨rfl, fun _ => rfl⟩,
       fun eq => flip_ne f.2 (congrArg (fun x => x.1.2) eq)⟩
  · intro e g f
    constructor
    · intro le v hv
      refine ⟨hv.1, ?_⟩
      intro eq
      change g = f at eq
      have ef : e = f := by simpa [discrete, eq] using le
      exact hv.2 ef
    · intro incl
      by_cases h : e = f
      · simp [discrete, h]
      · have hgf : g ≠ f := by
          intro gf
          have r := incl ((!f.1, f.2), f) ⟨rfl, fun ef => False.elim (h ef)⟩
          exact flip_ne f.1 (r.2 gf)
        simp [discrete, h, hgf]

theorem traditional (f : Value) :
    Traditional reach (S reach) ((!f.1, f.2), f) := by
  apply (traditional_iff ..).mpr
  refine ⟨fun h => flip_ne f.1 (h.2 rfl), (gap_iff ..).mpr ?_⟩
  refine ⟨((!f.1, !f.2), f), ⟨rfl, ?_⟩, ?_, fun h => flip_ne f.1 (h.2 rfl)⟩
  · intro eq
    exact False.elim (flip_ne f.1 (congrArg Prod.fst eq))
  · intro eq
    exact flip_ne f.2 (congrArg (fun x => x.1.2) eq)

end Four

/-! ### Two controls for the force of conditions 1 and 2 -/

namespace Controls

/-- Exact knowledge at the good point. Keep condition 2 but lose 1. -/
def precise (w v : Bool × Bool) : Prop :=
  v.2 = w.2 ∧ (w.1 = w.2 → v.1 = w.2)

theorem no_variation :
    (∀ w, precise w w) ∧ (∀ w v, precise w v → v.2 = w.2) ∧
    Ordered precise discrete ∧ ¬ Varies precise ∧
    ∀ w, ¬ Gap precise (S precise) w := by
  refine ⟨fun _ => ⟨rfl, fun h => h⟩, fun _ _ h => h.1, ?_, ?_, ?_⟩
  · intro e g f
    constructor
    · intro le v hv
      refine ⟨hv.1, ?_⟩
      intro eq
      change g = f at eq
      have ef : e = f := by simpa [discrete, eq] using le
      exact hv.2 ef
    · intro incl
      by_cases ef : e = f
      · simp [discrete, ef]
      · have gf : g ≠ f := fun eq => ef ((incl (e, f) ⟨rfl, fun h => h⟩).2 eq)
        simp [discrete, ef, gf]
  · intro varies
    obtain ⟨x, hx, ne⟩ := varies false
    exact ne (Prod.ext (hx.2 rfl) hx.1)
  · rintro ⟨a, b⟩ gap
    obtain ⟨⟨c, d⟩, h, ne, outside⟩ := (gap_iff ..).mp gap
    have bd : d = b := h.1
    subst d
    cases a <;> cases b <;> cases c <;> simp_all [S, precise]

/-- Know only the appearance. Keep condition 1 but lose 2. -/
def flat (w v : Bool × Bool) : Prop := v.2 = w.2

theorem no_growth :
    (∀ w, flat w w) ∧ (∀ w v, flat w v → v.2 = w.2) ∧
    Varies flat ∧ ¬ Ordered flat discrete ∧
    ∀ w, ¬ Gap flat (S flat) w := by
  refine ⟨fun _ => rfl, fun _ _ h => h, ?_, ?_, ?_⟩
  · intro f
    refine ⟨(!f, f), rfl, ?_⟩
    cases f <;> decide
  · intro ordered
    have absurd := (ordered false true true).mpr (fun _ h => h)
    simp [discrete] at absurd
  · rintro _ ⟨_, h, _, no⟩
    exact no h

end Controls
end Williamson

/-! ## The later Note. Relational and permissive versions

The first result is the exact frame equation behind the four cases
in Williamson's section 2. The last requires no accessibility analysis
of either operator and no multi-premise closure rule. -/

namespace Note

theorem frame_equation (R S : Relation W) (w : W) :
    (∀ p : Claim W, Box R w p ↔ p w ∧ Box S w p) ↔
    (∀ v, R w v ↔ S w v ∨ v = w) := by
  constructor
  · intro eq v
    constructor
    · intro hv
      exact (eq (fun x => S w x ∨ x = w)).mpr
        ⟨.inr rfl, fun _ h => .inl h⟩ v hv
    · have h := (eq (R w)).mp (fun _ t => t)
      rintro (b | rfl)
      · exact h.2 v b
      · exact h.1
  · intro row p
    constructor
    · intro h
      exact ⟨h w ((row w).mpr (.inr rfl)), fun v hv => h v ((row v).mpr (.inl hv))⟩
    · rintro ⟨t, b⟩ v hv
      rcases (row v).mp hv with hs | rfl
      · exact b v hs
      · exact t

/-- Two alternatives lost to knowledge while justification stays fixed. -/
theorem two_more {R S : Relation W} {good bad a b : W}
    (includes : ∀ x, S good x → R good x)
    (stable : ∀ x, S bad x ↔ S good x)
    (first : R bad a ∧ ¬ R good a) (second : R bad b ∧ ¬ R good b)
    (different : a ≠ b) : Gap R S bad := by
  apply (gap_iff ..).mpr
  by_cases eq : a = bad
  · exact ⟨b, second.1, fun he => different (eq.trans he.symm),
      fun s => second.2 (includes b ((stable b).mp s))⟩
  · exact ⟨a, first.1, eq, fun s => first.2 (includes a ((stable a).mp s))⟩

abbrev Operator (W : Type) := W → Claim W → Prop

def Single (J : Operator W) : Prop :=
  ∀ (w : W) (p q : Claim W), Entails p q → J w p → J w q

def Agglomerates (J : Operator W) : Prop :=
  ∀ (w : W) (p q : Claim W), J w p → J w q → J w (fun x => p x ∧ q x)

/-- A sufficient precisification of "nearly as strong" for the proof.
    At most one new world is allowed by q that p excluded. -/
def OneExtra (p q : Claim W) : Prop :=
  ∀ x y, q x → ¬ p x → q y → ¬ p y → x = y

def enlarge (p : Claim W) (x : W) : Claim W := fun v => p v ∨ v = x

theorem permissive {J K : Operator W} {good bad : W}
    (closes : Single J) (requiresJ : ∀ w q, K w q → J w q)
    (constant : ∀ q, J good q ↔ J bad q)
    (known : K good p) (loss : ∀ q, OneExtra p q → ¬ K bad q) :
    J bad (enlarge p bad) ∧ enlarge p bad bad ∧ ¬ K bad (enlarge p bad) := by
  have base := (constant p).mp (requiresJ _ _ known)
  refine ⟨closes bad p _ (fun _ h => .inl h) base, .inr rfl, loss _ ?_⟩
  intro x y hx fx hy fy
  exact (hx.resolve_left fx).trans (hy.resolve_left fy).symm

/-! A concrete neighbourhood model where permissions do not agglomerate.
    Knowledge is factive, implies justification and is closed under entailment.
    The bad case loses two possible exclusions. -/
namespace Example

inductive State where
  | a | b | c | d

open State

def J (_ : State) (p : Claim State) : Prop := (p a ∧ p b) ∨ (p b ∧ p c)
def K (w : State) (p : Claim State) : Prop :=
  match w with
  | a | b => p a ∧ p b
  | c | d => ∀ x, p x

def left (x : State) : Prop := x = a ∨ x = b
def right (x : State) : Prop := x = b ∨ x = c

theorem closes : Single J := by
  rintro _ _ _ step (h | h)
  · exact .inl ⟨step _ h.1, step _ h.2⟩
  · exact .inr ⟨step _ h.1, step _ h.2⟩

theorem knowledge :
    (∀ w p, K w p → p w) ∧ (∀ w p, K w p → J w p) ∧ Single K := by
  refine ⟨?_, ?_, ?_⟩
  · intro w p h
    cases w with
    | a => exact h.1
    | b => exact h.2
    | c => exact h c
    | d => exact h d
  · intro w p h
    cases w with
    | a | b => exact .inl h
    | c | d => exact .inl ⟨h a, h b⟩
  · intro w p q step h
    cases w with
    | a | b => exact ⟨step _ h.1, step _ h.2⟩
    | c | d => exact fun x => step x (h x)

theorem nonaggregation : ¬ Agglomerates J := by
  intro all
  have l : J d left := .inl ⟨.inl rfl, .inr rfl⟩
  have r : J d right := .inr ⟨.inl rfl, .inr rfl⟩
  have impossible := all d left right l r
  simp [J, left, right] at impossible

theorem loss (q : Claim State) (near : OneExtra left q) : ¬ K d q := by
  intro h
  have eq := near c d (h c) (by simp [left]) (h d) (by simp [left])
  exact State.noConfusion eq

theorem result :
    J d (enlarge left d) ∧ enlarge left d d ∧ ¬ K d (enlarge left d) :=
  permissive (good := a) closes knowledge.2.1 (fun _ => Iff.rfl)
    ⟨.inl rfl, .inr rfl⟩ loss

end Example
end Note

/-! ## Dependencies of each theorem -/

end Reconstruction

end Philosophy.Arguments.Gettier
end
