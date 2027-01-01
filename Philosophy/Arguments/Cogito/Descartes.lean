module

public import Std

@[expose] public section
namespace Philosophy.Arguments.Cogito

/-!
# Descartes' Cogito

Read `Scene` as event data and `Domain` as an interpretation of current
existence. A candidate center need not be in that domain. In particular,
neither being an index nor appearing in the agent relation proves existence.
All constraints relating these two interpretations are local hypotheses.
-/
namespace Cartesian

structure Sorts where
  World : Type
  Time : Type
  Token : Type
  Candidate : Type

variable {s : Sorts}

/-- An evaluation index. It can describe a mistake about who, when, or what. -/
structure Point (s : Sorts) where
  world : s.World
  time : s.Time
  token : s.Token
  center : s.Candidate

/-- The first two forms of episode are intentional. An echo can carry the
same text and an attributed name as a present act without being such an act. -/
inductive Mode where
  | conceive | avow | feel | echo | idle
  deriving DecidableEq

def Reflective (m : Mode) : Prop := m = .conceive ∨ m = .avow
def Mental (m : Mode) : Prop := Reflective m ∨ m = .feel

structure Scene (s : Sorts) where
  mode : s.World → s.Time → s.Token → Mode
  agent : s.World → s.Time → s.Token → s.Candidate → Prop
  bodily : s.World → s.Time → s.Candidate → Prop

abbrev Domain (s : Sorts) := s.World → s.Time → s.Candidate → Prop
abbrev ClassOfActs := Mode → Prop
abbrev State (s : Sorts) := Point s → Prop

def Live (m : Scene s) (k : ClassOfActs) (p : Point s) : Prop :=
  k (m.mode p.world p.time p.token)

def Mine (m : Scene s) (k : ClassOfActs) (p : Point s) : Prop :=
  Live m k p ∧ m.agent p.world p.time p.token p.center

/-- The contested bridge. For the selected class of episodes, actual
performance is strict in its agent position. No totality or uniqueness rule. -/
def Grounded (m : Scene s) (k : ClassOfActs) (d : Domain s) : Prop :=
  ∀ w t e x, k (m.mode w t e) → m.agent w t e x → d w t x

/-- The extension forced by the bridge, constructed from event data alone. -/
def Generated (m : Scene s) (k : ClassOfActs) : Domain s :=
  fun w t x => ∃ e, k (m.mode w t e) ∧ m.agent w t e x

def Thinks (m : Scene s) : Domain s := Generated m Mental

def Ego (d : Domain s) (p : Point s) : Prop := d p.world p.time p.center

theorem least_is_grounded (m : Scene s) (k : ClassOfActs) :
    Grounded m k (Generated m k) :=
  fun _ _ e _ live agent => ⟨e, live, agent⟩

theorem grounded_iff_inclusion (m : Scene s) (k : ClassOfActs) (d : Domain s) :
    Grounded m k d ↔ ∀ w t x, Generated m k w t x → d w t x := by
  constructor
  · intro g w t x h
    obtain ⟨e, live, agent⟩ := h
    exact g w t e x live agent
  · intro h w t e x live agent
    exact h w t x ⟨e, live, agent⟩

theorem token_existence {m : Scene s} {k : ClassOfActs} {d : Domain s}
    (g : Grounded m k d) {p : Point s} (h : Mine m k p) : Ego d p :=
  g p.world p.time p.token p.center h.1 h.2

/-! ## Inferential reading and the range of quantification -/

/-- The universal premise over candidate subjects has exactly the force of
mental strictness. The existential burden is visible in both directions. -/
theorem inference_iff (m : Scene s) (d : Domain s) :
    (∀ w t x, Thinks m w t x → d w t x) ↔ Grounded m Mental d :=
  (grounded_iff_inclusion m Mental d).symm

theorem inference {m : Scene s} {d : Domain s} (g : Grounded m Mental d)
    {p : Point s} (h : Thinks m p.world p.time p.center) : Ego d p :=
  (inference_iff m d).mpr g p.world p.time p.center h

/-- Quantifying only over existing individuals makes that premise trivial.
It gives no way to instantiate the premise at an arbitrary candidate. -/
theorem restricted_premise (m : Scene s) (d : Domain s) :
    ∀ w t x, d w t x → Thinks m w t x → d w t x :=
  fun _ _ _ present _ => present

theorem reflective_grounding {m : Scene s} {d : Domain s} (g : Grounded m Mental d) :
    Grounded m Reflective d :=
  fun w t e x r => g w t e x (Or.inl r)

/-! ## Performance and its content -/

inductive Ref (A : Type) where
  | self
  | named (a : A)

def denotes (p : Point s) : Ref s.Candidate → s.Candidate
  | .self => p.center
  | .named a => a

inductive Sentence (A : Type) where
  | present (r : Ref A)
  | thinking (r : Ref A)
  | embodied (r : Ref A)
  | neg (q : Sentence A)
  | both (q r : Sentence A)

abbrev Text (s : Sorts) := s.World → s.Time → s.Token → Sentence s.Candidate

def positive {A : Type} : Sentence A := .present .self
def negative {A : Type} : Sentence A := .neg positive

/-- A small language of contents. The term "self" denotes the center of the
alternative being evaluated. A name denotes the same candidate throughout. -/
def TrueAt (m : Scene s) (d : Domain s) (p : Point s) : Sentence s.Candidate → Prop
  | .present r => d p.world p.time (denotes p r)
  | .thinking r => Thinks m p.world p.time (denotes p r)
  | .embodied r => d p.world p.time (denotes p r) ∧ m.bodily p.world p.time (denotes p r)
  | .neg q => ¬ TrueAt m d p q
  | .both q r => TrueAt m d p q ∧ TrueAt m d p r

/-- Holding a token with content q fixed does not entail that q is true. -/
def Performs (m : Scene s) (script : Text s) (q : Sentence s.Candidate)
    (p : Point s) : Prop :=
  Mine m Reflective p ∧ script p.world p.time p.token = q

theorem verifies {m : Scene s} {d : Domain s} (g : Grounded m Reflective d)
    {script : Text s} {p : Point s} (h : Performs m script positive p) :
    TrueAt m d p positive := token_existence g h.1

theorem defeats {m : Scene s} {d : Domain s} (g : Grounded m Reflective d)
    {script : Text s} {p : Point s} (h : Performs m script negative p) :
    ¬ TrueAt m d p negative := fun denial => denial (token_existence g h.1)

/-- No assumptions about the truth of perceived objects or the source of
a deceptive thought occur in the argument. -/
theorem deceptive_episode {m : Scene s} {d : Domain s} (g : Grounded m Reflective d)
    {script : Text s} {q : Sentence s.Candidate} {p : Point s}
    (h : Performs m script q p ∧ ¬ TrueAt m d p q) :
    TrueAt m d p (.both positive (.neg q)) :=
  ⟨token_existence g h.1.1, h.2⟩

/-- Relabel the acts while leaving mode, agent and time fixed. This is a
test of uniform validity, not an assertion that all relabelings are possible. -/
def UniformPerformance (m : Scene s) (d : Domain s) : Prop :=
  ∀ (script : Text s) (p : Point s),
    (Performs m script positive p → TrueAt m d p positive) ∧
    (Performs m script negative p → ¬ TrueAt m d p negative)

theorem performance_iff (m : Scene s) (d : Domain s) :
    UniformPerformance m d ↔ Grounded m Reflective d := by
  constructor
  · intro h w t e x live agent
    exact (h (fun _ _ _ => positive) ⟨w,t,e,x⟩).1 ⟨⟨live, agent⟩, rfl⟩
  · intro g _ _
    exact ⟨verifies g, defeats g⟩

theorem inference_supports_performance {m : Scene s} {d : Domain s}
    (h : ∀ w t x, Thinks m w t x → d w t x) : UniformPerformance m d :=
  (performance_iff m d).mpr (reflective_grounding ((inference_iff m d).mp h))

/-- Holding the scene fixed, the readings agree for every domain exactly
when every thinker has some reflective episode at the same world and time.
The source of the separation is the scope of acts being considered. -/
theorem readings_agree_iff (m : Scene s) :
    (∀ d, UniformPerformance m d ↔ ∀ w t x, Thinks m w t x → d w t x) ↔
    ∀ w t x, Thinks m w t x → Generated m Reflective w t x := by
  constructor
  · intro h
    exact (h _).mp ((performance_iff m _).mpr (least_is_grounded m Reflective))
  · intro cover d
    constructor
    · intro uniform w t x hx
      exact (grounded_iff_inclusion m Reflective d).mp
        ((performance_iff m d).mp uniform) w t x (cover w t x hx)
    · exact inference_supports_performance

/-! ## Centered alternatives and evidence -/

/-- Restrict a prior to alternatives compatible with the evidence. -/
def update (prior evidence : State s) : State s := fun p => prior p ∧ evidence p

/-- A local epistemic guarantee. The current point must survive the update.
An inconsistent or false observation cannot settle anything at that point. -/
def Settles (i : State s) (actual : Point s) (claim : State s) : Prop :=
  i actual ∧ ∀ p, i p → claim p

/-- Doxastic support can be mistaken but requires at least one alternative. -/
def Accepts (i claim : State s) : Prop :=
  (∃ p, i p) ∧ ∀ p, i p → claim p

theorem factive {i claim : State s} {actual : Point s} (h : Settles i actual claim) :
    claim actual := h.2 actual h.1

theorem update_iff (i e q : State s) (actual : Point s) :
    Settles (update i e) actual q ↔
    i actual ∧ e actual ∧ ∀ p, i p → e p → q p := by
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2, fun p ip ep => h.2 p ⟨ip, ep⟩⟩
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, fun p hp => h.2.2 p hp.1 hp.2⟩

theorem attended_cogito {m : Scene s} {d : Domain s} (g : Grounded m Reflective d)
    {i : State s} {script : Text s} {q : Sentence s.Candidate} {actual : Point s}
    (prior : i actual) (act : Performs m script q actual) :
    Settles (update i (Performs m script q)) actual
      (fun p => TrueAt m d p (.both (.thinking .self) positive)) := by
  refine (update_iff _ _ _ _).mpr ⟨prior, act, ?_⟩
  intro p _ hp
  exact ⟨⟨p.token, Or.inl hp.1.1, hp.1.2⟩, token_existence g hp.1⟩

/-- An audience that identifies the performance as its own at every remaining
alternative cannot accept the denial. No factivity of belief is used. -/
theorem no_recognized_acceptance {m : Scene s} {d : Domain s}
    (g : Grounded m Reflective d) (i : State s) (script : Text s) :
    ¬ Accepts (update i (Performs m script negative)) (fun p => TrueAt m d p negative) := by
  intro h
  obtain ⟨p, hp⟩ := h.1
  exact defeats g hp.2 (h.2 p hp)

/-- Control for the move from unacceptability to falsity. A Moorean claim
says that q holds but is not accepted in this same fixed information state. -/
def Moore (i q : State s) (p : Point s) : Prop := q p ∧ ¬ Accepts i q

theorem cannot_accept_moore (i q : State s) : ¬ Accepts i (Moore i q) := by
  intro h
  obtain ⟨p, hp⟩ := h.1
  exact (h.2 p hp).2 ⟨h.1, fun u hu => (h.2 u hu).1⟩

/-- A stronger reading of deception. A person can accept the content of a
false thought. The doxastic alternatives preserve recognition of that act.
Their set need not contain the actual point. -/
def TakenIn (m : Scene s) (d : Domain s) (script : Text s) (q : Sentence s.Candidate)
    (p : Point s) (belief : State s) : Prop :=
  Performs m script q p ∧ ¬ TrueAt m d p q ∧
  Accepts belief (fun u => Performs m script q u ∧ TrueAt m d u q)

theorem deception_limit {m : Scene s} {d : Domain s} (g : Grounded m Reflective d)
    {script : Text s} {q : Sentence s.Candidate} {p : Point s} {belief : State s}
    (h : TakenIn m d script q p belief) :
    Ego d p ∧ Accepts belief (Ego d) ∧ q ≠ positive ∧ q ≠ negative := by
  refine ⟨token_existence g h.1.1, ⟨h.2.2.1, ?_⟩, ?_, ?_⟩
  · intro u hu
    exact token_existence g (h.2.2.2 u hu).1.1
  · intro e
    subst q
    exact h.2.1 (verifies g h.1)
  · intro e
    subst q
    obtain ⟨u, hu⟩ := h.2.2.1
    have b := h.2.2.2 u hu
    exact defeats g b.1 b.2

/-- For monotone claims, the least extension decides all domain completions.
The state is fixed independently of the interpretation of existence. -/
def Increasing (claim : Domain s → State s) : Prop :=
  ∀ (d u : Domain s), (∀ w t x, d w t x → u w t x) →
    ∀ p, claim d p → claim u p

theorem least_test {m : Scene s} {k : ClassOfActs} {i : State s} {actual : Point s}
    {claim : Domain s → State s} (inc : Increasing claim) :
    (∀ d, Grounded m k d → Settles i actual (claim d)) ↔
    Settles i actual (claim (Generated m k)) := by
  constructor
  · intro h
    exact h _ (least_is_grounded m k)
  · intro h d g
    exact ⟨h.1, fun p hp =>
      inc _ d ((grounded_iff_inclusion m k d).mp g) p (h.2 p hp)⟩

/-- A query can vary the time or the referent across alternatives. -/
def AtQuery (whenAt : Point s → s.Time) (target : Point s → s.Candidate)
    (d : Domain s) (p : Point s) : Prop := d p.world (whenAt p) (target p)

theorem query_iff (m : Scene s) (k : ClassOfActs) (i : State s) (actual : Point s)
    (whenAt : Point s → s.Time) (target : Point s → s.Candidate) :
    (∀ d, Grounded m k d → Settles i actual (AtQuery whenAt target d)) ↔
    i actual ∧ ∀ p, i p → ∃ e,
      k (m.mode p.world (whenAt p) e) ∧ m.agent p.world (whenAt p) e (target p) := by
  have inc : Increasing (AtQuery whenAt target) :=
    fun _ _ incl p => incl p.world (whenAt p) (target p)
  exact least_test (m := m) (k := k) (i := i) (actual := actual) inc

theorem self_iff (m : Scene s) (k : ClassOfActs) (i : State s) (actual : Point s) :
    (∀ d, Grounded m k d → Settles i actual (Ego d)) ↔
    i actual ∧ ∀ p, i p → Generated m k p.world p.time p.center :=
  query_iff m k i actual Point.time Point.center

/-- A precise version of the objection that impersonal evidence leaves out
the "I". The same evidence must remain possible on changing just the center. -/
def CenterBlind (i : State s) : Prop := ∀ p, i p → ∀ x, i {p with center := x}

theorem center_blind_iff (m : Scene s) (k : ClassOfActs) (i : State s)
    (actual : Point s) (blind : CenterBlind i) :
    (∀ d, Grounded m k d → Settles i actual (Ego d)) ↔
    i actual ∧ ∀ p, i p → ∀ x, Generated m k p.world p.time x := by
  apply (self_iff m k i actual).trans
  constructor
  · intro h
    exact ⟨h.1, fun p hp x => h.2 _ (blind p hp x)⟩
  · intro h
    exact ⟨h.1, fun p hp => h.2 p hp p.center⟩

theorem impersonal_is_blind (m : Scene s) (k : ClassOfActs) : CenterBlind (Live m k) :=
  fun _ h _ => h

/-- A constructive failure witness. When attribution is absent in even one
alternative, this specific interpretation defeats a domain-independent claim. -/
theorem least_countermodel {m : Scene s} {k : ClassOfActs} {i : State s}
    {p : Point s} (accessible : i p) (unowned : ¬ Generated m k p.world p.time p.center)
    (actual : Point s) :
    ∃ d, Grounded m k d ∧ ¬ Settles i actual (Ego d) :=
  ⟨Generated m k, least_is_grounded m k, fun h => unowned (h.2 p accessible)⟩

/-! ## What follows from *this* token?

The earlier minimum allows any simultaneous episode to supply a witness.
Now allow other episodes to vary while preserving the selected token's mode
and agent relation. The text can be held fixed throughout. -/

def SameToken (m n : Scene s) (p : Point s) : Prop :=
  n.mode p.world p.time p.token = m.mode p.world p.time p.token ∧
  ∀ x, n.agent p.world p.time p.token x ↔ m.agent p.world p.time p.token x

def FromToken (m : Scene s) (k : ClassOfActs) (p : Point s) : Prop :=
  ∀ n, SameToken m n p → ∀ d, Grounded n k d → Ego d p

/-- Keep all assignments intact and mute the other tokens. In particular,
this operation preserves totality and uniqueness of the agent relation. -/
def isolate [DecidableEq s.Token] (m : Scene s) (p : Point s) : Scene s :=
  {m with mode := fun w t e => if e = p.token then m.mode w t e else .idle}

theorem from_token_iff [DecidableEq s.Token] (m : Scene s) (k : ClassOfActs)
    (quiet : ¬ k .idle) (p : Point s) :
    FromToken m k p ↔ Mine m k p := by
  constructor
  · intro h
    have keep : SameToken m (isolate m p) p := ⟨ite_eq_left rfl, fun _ => Iff.rfl⟩
    obtain ⟨e, live, agent⟩ := h _ keep _ (least_is_grounded _ k)
    by_cases he : e = p.token
    · subst e
      exact ⟨Eq.mp (congrArg k keep.1) live, agent⟩
    · have off : (isolate m p).mode p.world p.time e = .idle := ite_eq_right he
      exact False.elim (quiet (Eq.mp (congrArg k off) live))
  · intro mine n same d g
    exact token_existence g ⟨Eq.mpr (congrArg k same.1) mine.1, (same.2 _).mpr mine.2⟩

/-! ## What must a first-person observation discriminate?

An observation is any function of a point. Knowing its value restricts the
state to its fiber. We do not assume the fiber contains only genuine acts.
-/

variable {O : Type}

def fiber (observe : Point s → O) (p : Point s) : State s :=
  fun u => observe u = observe p

def Certifies (m : Scene s) (k : ClassOfActs) (observe : Point s → O) : Prop :=
  ∀ p, Mine m k p → Settles (fiber observe p) p (FromToken m k)

/-- This is a semantic test. It need not be computable by the meditator. -/
def Discriminates (m : Scene s) (k : ClassOfActs) (observe : Point s → O) : Prop :=
  ∃ test : O → Prop, ∀ p, test (observe p) ↔ Mine m k p

theorem recognition_iff [DecidableEq s.Token] (m : Scene s) (k : ClassOfActs)
    (quiet : ¬ k .idle) (observe : Point s → O) :
    Certifies m k observe ↔ Discriminates m k observe := by
  constructor
  · intro h
    refine ⟨fun o => ∃ u, o = observe u ∧ Mine m k u, ?_⟩
    intro p
    constructor
    · rintro ⟨u, eq, act⟩
      exact (from_token_iff m k quiet p).mp ((h u act).2 p eq)
    · intro act
      exact ⟨p, rfl, act⟩
  · rintro ⟨test, good⟩ p mine
    refine ⟨rfl, ?_⟩
    intro u equal
    exact (from_token_iff m k quiet u).mpr
      ((good u).mp (Eq.mpr (congrArg test equal) ((good p).mpr mine)))

theorem collision [DecidableEq s.Token] {m : Scene s} {k : ClassOfActs}
    (quiet : ¬ k .idle) {observe : Point s → O} {p u : Point s}
    (mine : Mine m k p) (other : ¬ Mine m k u) (equal : observe u = observe p) :
    ¬ Certifies m k observe :=
  fun h => other ((from_token_iff m k quiet u).mp ((h p mine).2 u equal))

/-- Once independent evidence has passed the discrimination test, epistemic
support follows without taking recognition of ownership as the update rule. -/
theorem mediated_cogito {m : Scene s} {k : ClassOfActs} {d : Domain s}
    {observe : Point s → O} {p : Point s} (g : Grounded m k d)
    (cert : Certifies m k observe) (act : Mine m k p) :
    Settles (fiber observe p) p (Ego d) :=
  ⟨rfl, fun u hu => (cert p act).2 u hu m ⟨rfl, fun _ => Iff.rfl⟩ d g⟩

/-! An illustrative implementation of recognition, independent of the domain.
The tags need only distinguish candidate sources within one world and time.
They are a comparison case, not a physiological hypothesis. -/
structure Cues (s : Sorts) (O : Type) where
  source : s.World → s.Time → s.Token → O
  localTag : s.World → s.Time → s.Candidate → O

def readout (m : Scene s) (c : Cues s O) (p : Point s) : Mode × O × O :=
  (m.mode p.world p.time p.token, c.source p.world p.time p.token,
    c.localTag p.world p.time p.center)

def Assigned (m : Scene s) (k : ClassOfActs) : Prop :=
  ∀ w t e, k (m.mode w t e) → ∃ x, m.agent w t e x

def Accurate (m : Scene s) (k : ClassOfActs) (c : Cues s O) : Prop :=
  ∀ w t e x, k (m.mode w t e) → m.agent w t e x → c.source w t e = c.localTag w t x

def DistinctTags (c : Cues s O) : Prop :=
  ∀ w t x y, c.localTag w t x = c.localTag w t y → x = y

theorem cue_sufficiency [DecidableEq s.Token] {m : Scene s} {k : ClassOfActs}
    {c : Cues s O} (quiet : ¬ k .idle) (hasAgent : Assigned m k)
    (faithful : Accurate m k c) (separate : DistinctTags c) :
    Certifies m k (readout m c) := by
  apply (recognition_iff m k quiet (readout m c)).mpr
  refine ⟨fun r => k r.1 ∧ r.2.1 = r.2.2, ?_⟩
  intro p
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hasAgent p.world p.time p.token h.1
    have eq := separate p.world p.time x p.center
      ((faithful _ _ _ x h.1 hx).symm.trans h.2)
    exact ⟨h.1, Eq.mp (congrArg (m.agent _ _ _) eq) hx⟩
  · intro h
    exact ⟨h.1, faithful _ _ _ _ h.1 h.2⟩

/-! ## Concrete tests

Two candidates, three scenarios, two times, five tokens. Even the recorder
has a name attached to its output. In the base scene each live token has one
performer. Any changes to this interpretation in the tests are made explicit.
-/
namespace Tests

inductive World where | waking | deceived | recorder
  deriving DecidableEq
inductive Time where | now | later
  deriving DecidableEq
inductive Token where | affirmation | denial | aboutBo | body | sensation
  deriving DecidableEq
inductive Person where | ada | bo
  deriving DecidableEq

abbrev sig : Sorts := ⟨World, Time, Token, Person⟩

def speaker : World → Person
  | .waking => .ada
  | .deceived => .bo
  | .recorder => .ada

def liveMode : Token → Mode
  | .affirmation => .conceive
  | .denial => .avow
  | .aboutBo => .conceive
  | .body => .conceive
  | .sensation => .feel

def mode (w : World) (t : Time) (e : Token) : Mode :=
  match t with
  | .later => .idle
  | .now =>
    match w with
    | .waking => liveMode e
    | .deceived => liveMode e
    | .recorder => .echo

def scene : Scene sig where
  mode := mode
  agent := fun w _ _ x => x = speaker w
  bodily := fun w t x => w = .waking ∧ t = .now ∧ x = .ada

def text : Text sig := fun _ _ e =>
  match e with
  | .affirmation => positive
  | .denial => negative
  | .aboutBo => .neg (.present (.named .bo))
  | .body => .embodied .self
  | .sensation => .thinking .self

def domain : Domain sig := fun w t x => t = .now ∧ w ≠ .recorder ∧ x = speaker w

def anyone : State sig := fun _ => True
def nobody : Domain sig := fun _ _ _ => False

def actual : Point sig := ⟨.waking, .now, .affirmation, .ada⟩
def deceived : Point sig := ⟨.deceived, .now, .affirmation, .bo⟩
def swapped : Point sig := {actual with center := .bo}
def echo : Point sig := {actual with world := .recorder}
def denial : Point sig := {actual with token := .denial}
def mistaken : Point sig := {denial with center := .bo}
def aboutBo : Point sig := {actual with token := .aboutBo}
def illusion : Point sig := {deceived with token := .body}
def attentive : State sig := update anyone (Performs scene text positive)

theorem not_idle : ¬ Mental .idle := by
  rintro ((h | h) | h) <;> cases h

theorem not_echo : ¬ Mental .echo := by
  rintro ((h | h) | h) <;> cases h

theorem mental_grounded : Grounded scene Mental domain := by
  intro w t e x live who
  cases t with
  | later => exact False.elim (not_idle live)
  | now =>
    refine ⟨rfl, ?_, who⟩
    intro h
    subst w
    exact not_echo live

theorem reflective : Grounded scene Reflective domain := reflective_grounding mental_grounded

theorem unique_attribution (w : World) (t : Time) (e : Token) :
    ∃ x, scene.agent w t e x ∧ ∀ y, scene.agent w t e y → y = x :=
  ⟨speaker w, rfl, fun _ h => h⟩

theorem awake_act : Performs scene text positive actual := ⟨⟨Or.inl rfl, rfl⟩, rfl⟩
theorem deceived_act : Performs scene text positive deceived := ⟨⟨Or.inl rfl, rfl⟩, rfl⟩
theorem denial_act : Performs scene text negative denial := ⟨⟨Or.inr rfl, rfl⟩, rfl⟩

/-- The same episode data support opposing answers in the absence of
strictness. Even the restricted universal premise holds in the empty domain. -/
theorem bridge_matters :
    Mine scene Reflective actual ∧
    TrueAt scene nobody actual (.thinking .self) ∧
    (∀ w t x, nobody w t x → Thinks scene w t x → nobody w t x) ∧
    TrueAt scene domain actual positive ∧ TrueAt scene nobody actual negative ∧
    ¬ Grounded scene Reflective nobody :=
  ⟨awake_act.1, ⟨.affirmation, Or.inl awake_act.1.1, rfl⟩,
   restricted_premise scene nobody, verifies reflective awake_act,
   (fun h => h), fun h => verifies h awake_act⟩

/-- An impersonal observation can be right even when attributed to the
wrong center. The performer exists and is unique in this example. -/
theorem impersonal_gap :
    Settles (Live scene Reflective) actual
      (fun p => ∃ x, domain p.world p.time x ∧ Thinks scene p.world p.time x) ∧
    ¬ Settles (Live scene Reflective) actual (Ego domain) := by
  constructor
  · refine ⟨awake_act.1.1, ?_⟩
    intro p h
    have who : scene.agent p.world p.time p.token (speaker p.world) := rfl
    exact ⟨speaker p.world, reflective _ _ _ _ h who, p.token, Or.inl h, who⟩
  · intro h
    have contra := (h.2 swapped awake_act.1.1).2.2
    cases contra

/-- No requirement that every event have an owner is hidden in the semantics. -/
def ownerless : Scene sig := { scene with agent := fun _ _ _ _ => False }

theorem ownerless_case :
    Live ownerless Reflective actual ∧ Grounded ownerless Mental nobody ∧
    ¬ ∃ x, nobody actual.world actual.time x :=
  ⟨Or.inl rfl, (fun _ _ _ _ _ h => h), fun h => h.elim (fun _ hx => hx)⟩

/-- Knowing a wording and an attributed agent does not distinguish an
intentional present act from a recording. -/
def attributedText (p : Point sig) : Prop :=
  scene.agent p.world p.time p.token p.center ∧ text p.world p.time p.token = positive

theorem playback_gap :
    attributedText actual ∧ attributedText echo ∧ ¬ Mine scene Reflective echo ∧
    ¬ Settles attributedText actual (Ego domain) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro h
    cases h.1 with
    | inl h => cases h
    | inr h => cases h
  · intro h
    exact (h.2 echo ⟨rfl, rfl⟩).2.1 rfl

/-- An intentional self-denial can occur. Its truth fails. A denial
about another candidate can instead be true when performed by the same agent. -/
theorem denial_contrast :
    Performs scene text negative denial ∧ ¬ TrueAt scene domain denial negative ∧
    Performs scene text (.neg (.present (.named .bo))) aboutBo ∧
    TrueAt scene domain aboutBo (.neg (.present (.named .bo))) := by
  refine ⟨denial_act, defeats reflective denial_act, ⟨⟨Or.inl rfl, rfl⟩, rfl⟩, ?_⟩
  intro h
  cases h.2.2

/-- Misidentification permits support for the false denial in a non-factive
state. Recognition excludes it even when no premise of factive belief is made. -/
theorem acceptance_contrast :
    Performs scene text negative denial ∧
    Accepts (fun p => p = mistaken) (fun p => TrueAt scene domain p negative) ∧
    ¬ Accepts (update anyone (Performs scene text negative))
        (fun p => TrueAt scene domain p negative) := by
  refine ⟨denial_act, ⟨⟨mistaken, rfl⟩, ?_⟩, no_recognized_acceptance reflective anyone text⟩
  intro p hp
  subst p
  intro h
  cases h.2.2

/-- Centered existence and thought are settled despite a change in identity.
No one candidate's existence, and neither answer about embodiment, is settled. -/
theorem perspective_gap :
    Settles attentive actual (fun p => TrueAt scene domain p (.both (.thinking .self) positive)) ∧
    (∀ x, ¬ Settles attentive actual (fun p => TrueAt scene domain p (.present (.named x)))) ∧
    ¬ Settles attentive actual (fun p => TrueAt scene domain p (.embodied .self)) ∧
    ¬ Settles attentive actual (fun p => TrueAt scene domain p (.neg (.embodied .self))) := by
  have atA : attentive actual := ⟨True.intro, awake_act⟩
  have atB : attentive deceived := ⟨True.intro, deceived_act⟩
  refine ⟨attended_cogito (i := anyone) reflective True.intro awake_act, ?_, ?_, ?_⟩
  · intro x h
    cases x with
    | ada => cases (h.2 deceived atB).2.2
    | bo => cases (h.2 actual atA).2.2
  · intro h
    cases (h.2 deceived atB).2.1
  · intro h
    exact h.2 actual atA ⟨verifies reflective awake_act, rfl, rfl, rfl⟩

/-- The Moorean claim about embodiment is true yet unacceptable in the
same state. Hence the argument for existence must do more than exclude
acceptance of its denial. -/
def bodilyHere (p : Point sig) : Prop := TrueAt scene domain p (.embodied .self)

theorem unacceptability_insufficient :
    Moore attentive bodilyHere actual ∧ ¬ Accepts attentive (Moore attentive bodilyHere) := by
  refine ⟨⟨⟨verifies reflective awake_act, rfl, rfl, rfl⟩, ?_⟩,
    cannot_accept_moore attentive bodilyHere⟩
  intro h
  exact perspective_gap.2.2.1 ⟨⟨True.intro, awake_act⟩, h.2⟩

/-- A false content is actually entertained in the scenario called deceived.
The semantics allows the error while preserving the present thinker. -/
theorem error_without_annihilation :
    Performs scene text (.embodied .self) illusion ∧
    TrueAt scene domain illusion (.both positive (.neg (.embodied .self))) := by
  have h : Performs scene text (.embodied .self) illusion := ⟨⟨Or.inl rfl, rfl⟩, rfl⟩
  refine ⟨h, deceptive_episode reflective ⟨h, ?_⟩⟩
  intro body
  cases body.2.1

/-- A mistaken belief about embodiment is compatible with recognition.
This interpretation makes the premise of deception_limit satisfiable. -/
def plausible : Point sig := {actual with token := .body}
theorem deceived_believer :
    TakenIn scene domain text (.embodied .self) illusion (fun u => u = plausible) := by
  refine ⟨error_without_annihilation.1, error_without_annihilation.2.2,
    ⟨plausible, rfl⟩, ?_⟩
  intro u eq
  subst u
  exact ⟨⟨⟨Or.inl rfl, rfl⟩, rfl⟩, ⟨rfl, (fun h => by cases h), rfl⟩, rfl, rfl, rfl⟩

theorem no_persistence :
    Ego domain actual ∧ ¬ domain actual.world .later actual.center ∧
    ¬ Settles attentive actual (AtQuery (fun _ => .later) Point.center domain) := by
  have gone : ¬ domain actual.world .later actual.center := by
    intro h
    cases h.1
  exact ⟨verifies reflective awake_act, gone, fun h => gone (factive h)⟩

theorem empty_information_fails (q : State sig) :
    ¬ Settles (fun _ => False) actual q ∧ ¬ Accepts (fun _ => False) q :=
  ⟨fun h => h.1, fun h => h.1.elim (fun _ hp => hp)⟩

/-- Test the logical gap between the two readings. Move the agent of one
non-reflective sensation without changing the grounding of reflective acts. -/
def split : Scene sig :=
  {scene with agent := fun w _ e x =>
    match e with
    | .affirmation => x = speaker w
    | .denial => x = speaker w
    | .aboutBo => x = speaker w
    | .body => x = speaker w
    | .sensation => x = .bo}

theorem split_grounded : Grounded split Reflective domain := by
  intro w t e x h a
  apply reflective w t e x h
  cases e with
  | affirmation | denial | aboutBo | body => exact a
  | sensation =>
    cases t <;> cases w <;> rcases h with h | h <;> cases h

theorem performance_weaker :
    UniformPerformance split domain ∧
    Performs split text positive actual ∧ Performs split text negative denial ∧
    ¬ (∀ w t x, Thinks split w t x → domain w t x) := by
  refine ⟨(performance_iff split domain).mpr split_grounded,
    ⟨⟨Or.inl rfl, rfl⟩, rfl⟩, ⟨⟨Or.inr rfl, rfl⟩, rfl⟩, ?_⟩
  intro h
  have wrong := h .waking .now .bo ⟨.sensation, Or.inr rfl, rfl⟩
  cases wrong.2.2

/-- Another token can accidentally force the right conclusion in a fixed
scene. This does not make the presented token sufficient on its own. -/
theorem other_token_accident :
    (∀ d, Grounded split Mental d → Ego d swapped) ∧ ¬ FromToken split Mental swapped := by
  constructor
  · intro d g
    exact g .waking .now .sensation .bo (Or.inr rfl) rfl
  · intro h
    have attributed := ((from_token_iff split Mental not_idle swapped).mp h).2
    cases attributed

/-! The observation tests vary one condition at a time. -/

theorem quiet : ¬ Reflective .idle := fun h => not_idle (Or.inl h)

theorem assigned : Assigned scene Reflective :=
  fun w _ _ _ => ⟨speaker w, rfl⟩

def faithfulCues : Cues sig Person where
  source := fun w _ _ => speaker w
  localTag := fun _ _ x => x

theorem calibrated_evidence :
    Certifies scene Reflective (readout scene faithfulCues) ∧
    Settles (fiber (readout scene faithfulCues) actual) actual (Ego domain) := by
  have cert : Certifies scene Reflective (readout scene faithfulCues) :=
    cue_sufficiency quiet assigned (fun _ _ _ _ _ h => Eq.symm h) (fun _ _ _ _ eq => eq)
  exact ⟨cert, mediated_cogito reflective cert awake_act.1⟩

theorem blind_observation {observe : Point sig → O} (blind : observe swapped = observe actual) :
    ¬ Certifies scene Reflective observe := by
  exact collision quiet awake_act.1 (fun h => by cases h.2) blind

def indistinct : Cues sig Unit where
  source := fun _ _ _ => ()
  localTag := fun _ _ _ => ()

theorem without_distinct_tags :
    Assigned scene Reflective ∧ Accurate scene Reflective indistinct ∧
    ¬ DistinctTags indistinct ∧ ¬ Certifies scene Reflective (readout scene indistinct) := by
  refine ⟨assigned, fun _ _ _ _ _ _ => rfl, ?_, blind_observation rfl⟩
  intro h
  cases h .waking .now .ada .bo rfl

def wrongSource : Cues sig Person where
  source := fun _ _ _ => .ada
  localTag := fun _ _ x => x

def falseMatch : Point sig := {deceived with center := .ada}

theorem without_accuracy :
    Assigned scene Reflective ∧ DistinctTags wrongSource ∧
    ¬ Accurate scene Reflective wrongSource ∧
    ¬ Certifies scene Reflective (readout scene wrongSource) := by
  refine ⟨assigned, fun _ _ _ _ eq => eq, ?_, ?_⟩
  · intro h
    cases h .deceived .now .affirmation .bo (Or.inl rfl) rfl
  · exact collision (u := falseMatch) quiet awake_act.1 (fun h => by cases h.2) rfl

def intermittent : Scene sig :=
  {scene with agent := fun w _ _ x => w = .waking ∧ x = .ada}

theorem without_assignment :
    Accurate intermittent Reflective wrongSource ∧ DistinctTags wrongSource ∧
    ¬ Assigned intermittent Reflective ∧
    ¬ Certifies intermittent Reflective (readout intermittent wrongSource) := by
  refine ⟨fun _ _ _ _ _ h => Eq.symm h.2, fun _ _ _ _ eq => eq, ?_, ?_⟩
  · intro h
    obtain ⟨_, who⟩ := h .deceived .now .affirmation (Or.inl rfl)
    cases who.1
  · have mine : Mine intermittent Reflective actual := ⟨Or.inl rfl, rfl, rfl⟩
    exact collision (u := falseMatch) quiet mine (fun h => by cases h.2.1) rfl

end Tests

end Cartesian

-- Additional witnesses for the two alternate readings in this preview.
namespace Cartesian.Tests

theorem someone :
    Grounded scene Mental domain ∧
    (∃ x, Thinks scene swapped.world swapped.time x) ∧
    ¬ Ego domain swapped := by
  refine ⟨mental_grounded, ⟨.ada, .affirmation, Or.inl (Or.inl rfl), rfl⟩, ?_⟩
  intro h
  cases h.2.2

theorem earlier :
    Grounded scene Mental domain ∧
    Thinks scene actual.world .now actual.center ∧
    ¬ domain actual.world .later actual.center := by
  refine ⟨mental_grounded, ⟨.affirmation, Or.inl (Or.inl rfl), rfl⟩, ?_⟩
  intro h
  cases h.1

end Cartesian.Tests

end Philosophy.Arguments.Cogito
