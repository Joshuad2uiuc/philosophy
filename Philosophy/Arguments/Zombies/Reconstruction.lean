module

public import Std

/-!
# Chalmers — Philosophical zombies

Would a world without experience that matches all the roles described by physics also match the
properties that fill those roles?
-/

@[expose] public section
namespace Philosophy.Arguments.Zombies

namespace Reconstruction

/- A four-letter fragment of Chalmers's PTI argument. P is the actual
   physical description, T a minimality clause, I the locating facts
   and Q a truth about phenomenal consciousness. -/
inductive Letter where | P | T | I | Q
inductive Sentence where
  | atom (a : Letter)
  | neg (f : Sentence)
  | conj (a b : Sentence)

open Letter Sentence

abbrev Assignment := Letter → Prop

def holds (v : Assignment) : Sentence → Prop
  | atom a => v a
  | neg f => ¬ holds v f
  | conj f g => holds v f ∧ holds v g

def PT := conj (atom P) (atom T)
def demand := conj (conj PT (atom I)) (neg (atom Q))
def duplicate := conj PT (neg (atom Q))
def withoutTotality := conj (conj (atom P) (atom I)) (neg (atom Q))

/- A centre includes a world and a location. 'shape' records actual
   structure including laws and distributions. 'filler' records what
   realizes those roles. Q is free to have genuinely different readings. -/
structure Space (C W Shape Stuff Loc : Type) where
  actual : C
  base : C → W
  mark : C → Loc
  shape : W → Shape
  filler : W → Stuff
  minimal : W → Prop
  minimalHere : minimal (base actual)
  experience : C → W → Prop

variable {C W Shape Stuff Loc H : Type}

namespace Space
variable (m : Space C W Shape Stuff Loc)

def here := m.base m.actual
def Located (c : C) := m.mark c = m.mark m.actual
def SameRoles (w : W) := m.shape w = m.shape m.here
def Structural (w : W) := m.SameRoles w ∧ m.minimal w
def Full (w : W) := m.Structural w ∧ m.filler w = m.filler m.here

/-- First argument is the hypothesis about actuality. The second
    is the counterfactual circumstance of evaluation. -/
def cell (c : C) (w : W) : Assignment
  | P => m.SameRoles w ∧ m.filler w = m.filler (m.base c)
  | T => m.minimal w
  | I => m.Located c
  | Q => m.experience c w

def diagonal (c : C) : Assignment := m.cell c (m.base c)
def row (w : W) : Assignment := m.cell m.actual w
def One (f : Sentence) := ∃ c, holds (m.diagonal c) f
def Two (f : Sentence) := ∃ w, holds (m.row w) f

def q1 (c : C) := m.diagonal c Q
def q2 (w : W) := m.row w Q

theorem at_actual (f : Sentence) :
    holds (m.diagonal m.actual) f ↔ holds (m.row m.here) f := Iff.rfl

theorem primary_test (c : C) :
    holds (m.diagonal c) demand ↔
    m.Structural (m.base c) ∧ m.Located c ∧ ¬ m.q1 c :=
  ⟨fun h => ⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨⟨h.1.1, rfl⟩, h.1.2⟩, h.2.1⟩, h.2.2⟩⟩

theorem secondary_test (w : W) :
    holds (m.row w) duplicate ↔ m.Full w ∧ ¬ m.q2 w :=
  ⟨fun h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.1.1.2⟩, h.2⟩,
    fun h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.1.1.2⟩, h.2⟩⟩

theorem actual_full : m.Full m.here := ⟨⟨rfl, m.minimalHere⟩, rfl⟩

/-- A local modal commitment, formulated as agreement with the actual
    fact. It has content even if experience is absent at the actual centre. -/
def Fixed (fact : W → Prop) := ∀ w, m.Full w → (fact w ↔ fact m.here)

def MissingAtRoles (fact : W → Prop) := ∃ w, m.Structural w ∧ ¬ fact w

/-- This modal pattern by itself does not say what the fillers are,
    nor that they constitute experience. -/
def RussellianPattern (fact : W → Prop) :=
  m.Fixed fact ∧ ∃ w, m.Structural w ∧ m.filler w ≠ m.filler m.here ∧ ¬ fact w

theorem pattern_iff {fact : W → Prop} (actual : fact m.here) :
    m.RussellianPattern fact ↔ m.Fixed fact ∧ m.MissingAtRoles fact := by
  constructor
  · rintro ⟨fixed, w, roles, _, absent⟩
    exact ⟨fixed, w, roles, absent⟩
  · rintro ⟨fixed, w, roles, absent⟩
    exact ⟨fixed, w, roles,
      fun eq => absent ((fixed w ⟨roles, eq⟩).mpr actual), absent⟩

theorem modal_commitment (actual : m.q2 m.here) :
    m.Two duplicate ↔ ¬ m.Fixed m.q2 := by
  constructor
  · rintro ⟨w, test⟩ fixed
    obtain ⟨full, absent⟩ := (m.secondary_test w).mp test
    exact absent ((fixed w full).mpr actual)
  · intro fails
    apply Classical.byContradiction
    intro none
    apply fails
    intro w full
    exact ⟨fun _ => actual, fun _ => Classical.byContradiction (fun absent =>
      none ⟨w, (m.secondary_test w).mpr ⟨full, absent⟩⟩)⟩

/-- Only one direction of alignment, only on relevant centres, is needed. -/
def Alignment := ∀ c, m.Structural (m.base c) → m.Located c → m.q2 (m.base c) → m.q1 c

def Coverage := ∀ w, m.Structural w → ∃ c, m.base c = w ∧ m.Located c

theorem role_witness (align : m.Alignment) (one : m.One demand) :
    m.MissingAtRoles m.q2 := by
  obtain ⟨c, yes⟩ := one
  obtain ⟨roles, loc, absent⟩ := (m.primary_test c).mp yes
  exact ⟨_, roles, fun present => absent (align c roles loc present)⟩

/-- An exact diagnosis of a primary zombie without a secondary one.
    Coverage and the reverse implication for Q are used only from right to left. -/
theorem gap_iff (actual : m.q2 m.here) (align : m.Alignment) (cover : m.Coverage)
    (back : ∀ c, m.Structural (m.base c) → m.Located c → m.q1 c → m.q2 (m.base c)) :
    (m.One demand ∧ ¬ m.Two duplicate) ↔ m.RussellianPattern m.q2 := by
  constructor
  · rintro ⟨one, no⟩
    refine (m.pattern_iff actual).mpr ⟨?_, m.role_witness align one⟩
    exact Classical.byContradiction (fun fails => no ((m.modal_commitment actual).mpr fails))
  · rintro ⟨fixed, w, roles, _, absent⟩
    obtain ⟨c, rfl, loc⟩ := cover w roles
    refine ⟨⟨c, (m.primary_test c).mpr ⟨roles, loc, ?_⟩⟩, ?_⟩
    · exact fun yes => absent (back c roles loc yes)
    · exact fun two => ((m.modal_commitment actual).mp two) fixed

theorem split (actual : m.q2 m.here) (align : m.Alignment) (one : m.One demand) :
    (m.Two duplicate ∧ ¬ m.Fixed m.q2) ∨ m.RussellianPattern m.q2 := by
  by_cases fixed : m.Fixed m.q2
  · exact .inr ((m.pattern_iff actual).mpr ⟨fixed, m.role_witness align one⟩)
  · exact .inl ⟨(m.modal_commitment actual).mpr fixed, fixed⟩

theorem roles_necessitate_fillers
    (rigid : ∀ w, m.Structural w → m.filler w = m.filler m.here)
    (align : m.Alignment) (one : m.One demand) : m.Two duplicate := by
  obtain ⟨w, roles, absent⟩ := m.role_witness align one
  exact ⟨w, (m.secondary_test w).mpr ⟨⟨roles, rigid w roles⟩, absent⟩⟩

/- A second route when Q has distinct intensions. Can its primary
   classification at the right location be represented by some
   objective property of the underlying world? -/
def LocatesQ := ∀ c d, m.Located c → m.Located d → m.base c = m.base d → (m.q1 c ↔ m.q1 d)
def Represents (fact : W → Prop) := ∀ c, m.Located c → (m.q1 c ↔ fact (m.base c))

theorem objective_iff : m.LocatesQ ↔ ∃ fact, m.Represents fact := by
  constructor
  · intro locates
    refine ⟨fun w => ∃ c, m.base c = w ∧ m.Located c ∧ m.q1 c, ?_⟩
    intro c hc
    constructor
    · exact fun yes => ⟨c, rfl, hc, yes⟩
    · rintro ⟨d, same, hd, yes⟩
      exact (locates d c hd hc same).mp yes
  · rintro ⟨fact, rep⟩ c d hc hd same
    rw [rep c hc, rep d hd, same]

/-- This conclusion concerns the represented fact, which need not
    be Q under its secondary intension. -/
theorem presentation_route (actual : m.q2 m.here) (locates : m.LocatesQ)
    (one : m.One demand) :
    ∃ fact, m.Represents fact ∧ fact m.here ∧
      (¬ m.Fixed fact ∨ m.RussellianPattern fact) := by
  obtain ⟨f, rep⟩ := m.objective_iff.mp locates
  have present : f m.here := (rep m.actual rfl).mp actual
  refine ⟨f, rep, present, ?_⟩
  by_cases fixed : m.Fixed f
  · obtain ⟨c, yes⟩ := one
    obtain ⟨roles, loc, absent⟩ := (m.primary_test c).mp yes
    exact .inr ((m.pattern_iff present).mpr ⟨fixed, m.base c, roles,
      fun got => absent ((rep c loc).mpr got)⟩)
  · exact .inl fixed

end Space

/- Hypotheses are independent of centred worlds. An abstract test at
   level n may defeat a description which survived earlier tests.
   This is an explicit idealization of reflection, not a decision
   procedure for what an ideal reasoner could conceive. -/
structure Inquiry (H : Type) where
  profile : H → Assignment
  pictured : H → Prop
  live : Nat → H → Prop
  refines : ∀ n k, n ≤ k → ∀ h, live k h → live n h

namespace Inquiry
variable (i : Inquiry H) (m : Space C W Shape Stuff Loc)

def Initial (f : Sentence) := ∃ h, holds (i.profile h) f ∧ i.pictured h ∧ i.live 0 h
def Positive (f : Sentence) := ∃ h, holds (i.profile h) f ∧ i.pictured h ∧ ∀ n, i.live n h
def Negative (f : Sentence) := ∀ n, ∃ h, holds (i.profile h) f ∧ i.live n h
def CPplus := ∀ f, i.Positive f → m.One f
def CPminus := ∀ f, i.Negative f → m.One f

def Realized := ∀ h, i.pictured h → (∀ n, i.live n h) →
  ∃ c, ∀ a, m.diagonal c a ↔ i.profile h a

theorem positive_implies {f : Sentence} (w : i.Positive f) : i.Initial f ∧ i.Negative f := by
  obtain ⟨h, yes, pic, ok⟩ := w
  exact ⟨⟨h, yes, pic, ok 0⟩, fun n => ⟨h, yes, ok n⟩⟩

theorem stronger (bridge : i.CPminus m) : i.CPplus m :=
  fun f witness => bridge f (i.positive_implies witness).2

/-- For a finite stock of hypotheses, if each positive candidate
    can be knocked out, all can be knocked out at a common stage. -/
theorem uniform_defeat (f : Sentence) (no : ¬ i.Positive f) (stock : List H) :
    ∃ n, ∀ h ∈ stock, holds (i.profile h) f → i.pictured h → ¬ i.live n h := by
  induction stock with
  | nil => exact ⟨0, by simp⟩
  | cons a rest ih =>
    obtain ⟨k, old⟩ := ih
    have first : ∃ n, holds (i.profile a) f → i.pictured a → ¬ i.live n a := by
      by_cases matchA : holds (i.profile a) f ∧ i.pictured a
      · have loses : ¬ ∀ n, i.live n a := fun survives => no ⟨a, matchA.1, matchA.2, survives⟩
        obtain ⟨n, dead⟩ := Classical.not_forall.mp loses
        exact ⟨n, fun _ _ => dead⟩
      · exact ⟨0, fun yes pic _ => matchA ⟨yes, pic⟩⟩
    obtain ⟨j, dead⟩ := first
    refine ⟨max k j, ?_⟩
    intro h member yes pic live
    rcases List.mem_cons.mp member with rfl | other
    · exact dead yes pic (i.refines _ _ (Nat.le_max_right _ _) _ live)
    · exact old h other yes pic (i.refines _ _ (Nat.le_max_left _ _) _ live)

theorem finite_coincidence (f : Sentence) (stock : List H)
    (covers : ∀ h, holds (i.profile h) f → h ∈ stock ∧ i.pictured h) :
    i.Negative f ↔ i.Positive f := by
  refine ⟨?_, fun w => (i.positive_implies w).2⟩
  intro neg
  apply Classical.byContradiction
  intro no
  obtain ⟨n, defeated⟩ := i.uniform_defeat f no stock
  obtain ⟨h, yes, alive⟩ := neg n
  exact defeated h (covers h yes).1 yes (covers h yes).2 alive

/- A complete four-letter diagram can be expressed as one sentence. -/
open Classical in
noncomputable def literal (v : Assignment) (a : Letter) : Sentence :=
  if v a then atom a else neg (atom a)

noncomputable def describe (v : Assignment) : Sentence :=
  conj (literal v P) (conj (literal v T) (conj (literal v I) (literal v Q)))

theorem literal_iff (u v : Assignment) (a : Letter) :
    holds u (literal v a) ↔ (u a ↔ v a) := by
  classical
  by_cases yes : v a <;> simp [literal, yes, holds]

theorem diagram (u v : Assignment) :
    holds u (describe v) ↔ ∀ a, u a ↔ v a := by
  unfold describe
  rw [holds, holds, holds, literal_iff, literal_iff, literal_iff, literal_iff]
  constructor
  · rintro ⟨p, t, j, q⟩ a
    cases a
    · exact p
    · exact t
    · exact j
    · exact q
  · exact fun all => ⟨all P, all T, all I, all Q⟩

theorem cp_exact : i.CPplus m ↔ i.Realized m := by
  constructor
  · intro cp h pic live
    obtain ⟨c, verified⟩ := cp (describe (i.profile h))
      ⟨h, (diagram _ _).mpr (fun _ => Iff.rfl), pic, live⟩
    exact ⟨c, (diagram _ _).mp verified⟩
  · rintro realized f ⟨h, yes, pic, live⟩
    obtain ⟨c, correspond⟩ := realized h pic live
    have eq : m.diagonal c = i.profile h := funext (fun a => propext (correspond a))
    exact ⟨c, eq.symm ▸ yes⟩

theorem two_dimensional (actual : m.q2 m.here) (think : i.Positive demand)
    (bridge : i.Realized m) (align : m.Alignment) :
    (m.Two duplicate ∧ ¬ m.Fixed m.q2) ∨ m.RussellianPattern m.q2 :=
  m.split actual align ((i.cp_exact m).mpr bridge _ think)

end Inquiry

/- Controls. In both central examples all worlds are minimal and
   share the same structural profile. The actual world is true.
   The first argument to 'experience' fixes which world is treated
   as actual. The second indexes the counterfactual circumstance. -/
def trial (filler : Bool → Bool) (experience : Bool → Bool → Prop) :
    Space Bool Bool Unit Bool Unit where
  actual := true
  base := id
  mark := fun _ => ()
  shape := fun _ => ()
  filler := filler
  minimal := fun _ => True
  minimalHere := True.intro
  experience := experience

def ordinary := trial (fun _ => true) (fun _ w => w = true)
def intrinsic := trial id (fun _ w => w = true)
def closedWorld := trial (fun _ => true) (fun _ _ => True)
def shiftedQ := trial (fun _ => true) (fun c _ => c = true)
def silent := trial (fun _ => true) (fun _ _ => False)

def testProfile (conscious : Bool) : Assignment
  | P | T | I => True
  | Q => conscious = true

def openInquiry : Inquiry Bool where
  profile := testProfile
  pictured := fun _ => True
  live := fun _ _ => True
  refines := fun _ _ _ _ h => h

theorem profile_zombie (c : Bool) : holds (testProfile c) demand ↔ c = false := by
  cases c <;> simp [demand, PT, holds, testProfile]

theorem surviving_scenario : openInquiry.Positive demand :=
  ⟨false, (profile_zombie _).mpr rfl, True.intro, fun _ => True.intro⟩

theorem plenitude (f : Bool → Bool) :
    openInquiry.Realized (trial f (fun _ w => w = true)) := by
  intro c _ _
  refine ⟨c, ?_⟩
  intro a
  cases a
  · exact ⟨fun _ => True.intro, fun _ => ⟨rfl, rfl⟩⟩
  · exact Iff.rfl
  · exact ⟨fun _ => True.intro, fun _ => rfl⟩
  · exact Iff.rfl

theorem direct_result :
    openInquiry.Positive demand ∧ openInquiry.CPplus ordinary ∧
    ordinary.Alignment ∧ ordinary.q2 ordinary.here ∧
    ordinary.Two duplicate ∧ ¬ ordinary.Fixed ordinary.q2 := by
  have bridge := (openInquiry.cp_exact ordinary).mpr (plenitude _)
  have align : ordinary.Alignment := fun _ _ _ h => h
  have two := ordinary.roles_necessitate_fillers (fun _ _ => rfl) align
    (bridge _ surviving_scenario)
  exact ⟨surviving_scenario, bridge, align, rfl, two,
    (ordinary.modal_commitment rfl).mp two⟩

/-- Same diagonal truth profiles as ordinary. The off-diagonal
    physical evaluation now tests for a different actual filler. -/
theorem russellian_reply :
    openInquiry.Positive demand ∧ openInquiry.CPplus intrinsic ∧
    intrinsic.Alignment ∧ intrinsic.q2 intrinsic.here ∧ intrinsic.One demand ∧
    ¬ intrinsic.Two duplicate ∧ intrinsic.RussellianPattern intrinsic.q2 ∧
    (∀ c, ordinary.diagonal c = intrinsic.diagonal c) := by
  have bridge := (openInquiry.cp_exact intrinsic).mpr (plenitude _)
  have fixed : intrinsic.Fixed intrinsic.q2 := by
    intro w full
    have h : w = true := full.2
    rw [h]
    exact Iff.rfl
  have one := bridge _ surviving_scenario
  have align : intrinsic.Alignment := fun _ _ _ h => h
  refine ⟨surviving_scenario, bridge, align, rfl, one,
    fun two => ((intrinsic.modal_commitment rfl).mp two) fixed,
    (intrinsic.pattern_iff (fact := intrinsic.q2) rfl).mpr ⟨fixed, intrinsic.role_witness align one⟩, ?_⟩
  intro c
  funext a
  cases a
  · exact propext ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · rfl
  · rfl
  · rfl

theorem ideal_without_bridge :
    openInquiry.Positive demand ∧ ¬ openInquiry.CPplus closedWorld ∧
    closedWorld.q2 closedWorld.here ∧ closedWorld.Alignment ∧
    ¬ closedWorld.One demand ∧ closedWorld.Fixed closedWorld.q2 := by
  have none : ¬ closedWorld.One demand := by
    rintro ⟨c, yes⟩
    exact ((closedWorld.primary_test c).mp yes).2.2 True.intro
  exact ⟨surviving_scenario, fun cp => none (cp _ surviving_scenario),
    True.intro, fun _ _ _ h => h, none, fun _ _ => Iff.rfl⟩

def defeated : Inquiry Bool :=
  { openInquiry with
    live := fun n h => n = 0 ∨ h = true
    refines := by
      rintro n k le h (hk | yes)
      · exact .inl (by omega)
      · exact .inr yes }

theorem first_impression :
    defeated.Initial demand ∧ ¬ defeated.Negative demand ∧
    ¬ defeated.Positive demand ∧ defeated.CPplus closedWorld := by
  have excluded : ¬ defeated.Negative demand := by
    intro left
    obtain ⟨h, yes, survives⟩ := left 1
    have no := (profile_zombie h).mp yes
    rcases survives with impossible | ok
    · cases impossible
    · exact Bool.noConfusion (no.symm.trans ok)
  refine ⟨⟨false, (profile_zombie _).mpr rfl, True.intro, .inl rfl⟩, excluded,
    fun pos => excluded (defeated.positive_implies pos).2,
    (defeated.cp_exact _).mpr ?_⟩
  intro h _ live
  have yes : h = true := (live 1).resolve_left (by decide)
  subst h
  refine ⟨true, ?_⟩
  intro a
  cases a
  · exact ⟨fun _ => True.intro, fun _ => ⟨rfl, rfl⟩⟩
  · exact Iff.rfl
  · exact ⟨fun _ => True.intro, fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun _ => True.intro⟩

/-- Each detailed description has a finite flaw. There is no uniform
    bound on the reflection needed to expose all such flaws. -/
def postponement : Inquiry Nat where
  profile := fun h => testProfile (decide (h = 0))
  pictured := fun _ => True
  live := fun n h => h = 0 ∨ n ≤ h
  refines := fun _ _ h _ p => p.imp_right (Nat.le_trans h)

theorem moving_witness :
    postponement.Negative demand ∧ ¬ postponement.Positive demand ∧
    postponement.Positive (atom Q) ∧ postponement.CPplus closedWorld ∧
    ¬ postponement.CPminus closedWorld := by
  have neg : postponement.Negative demand := by
    intro n
    refine ⟨n+1, (profile_zombie _).mpr (decide_eq_false (Nat.succ_ne_zero _)),
      .inr (Nat.le_succ n)⟩
  have only (h : Nat) (live : ∀ n, postponement.live n h) : h = 0 :=
    (live (h+1)).resolve_right (Nat.not_succ_le_self h)
  have blocked : ¬ postponement.Positive demand := by
    rintro ⟨h, yes, _, live⟩
    have eq := only h live
    subst h
    exact Bool.noConfusion ((profile_zombie true).mp yes)
  refine ⟨neg, blocked, ⟨0, rfl, True.intro, fun _ => .inl rfl⟩,
    (postponement.cp_exact closedWorld).mpr ?_,
    fun cp => ideal_without_bridge.2.2.2.2.1 (cp _ neg)⟩
  intro h _ live
  have eq := only h live
  subst h
  exact (defeated.cp_exact _).mp first_impression.2.2.2 true True.intro (fun _ => .inr rfl)

/-- A parity control. A world with no experience can be an exact
    duplicate of itself while its own phenomenal profile remains fixed. -/
theorem parity :
    ¬ silent.q2 silent.here ∧ silent.Two duplicate ∧ silent.Fixed silent.q2 :=
  ⟨fun no => no, ⟨silent.here, (silent.secondary_test _).mpr
    ⟨silent.actual_full, fun no => no⟩⟩, fun _ _ => Iff.rfl⟩

/-- Here the relevant location is completely fixed. The first
    evaluation tracks one objective fact and the second a different one. -/
theorem presentation_shift :
    shiftedQ.One demand ∧ shiftedQ.LocatesQ ∧ ¬ shiftedQ.Alignment ∧
    shiftedQ.Fixed shiftedQ.q2 ∧ ¬ shiftedQ.Two duplicate ∧
    ¬ shiftedQ.RussellianPattern shiftedQ.q2 ∧
    (∀ fact, shiftedQ.Represents fact → ¬ shiftedQ.Fixed fact) := by
  have one : shiftedQ.One demand :=
    ⟨false, (shiftedQ.primary_test _).mpr
      ⟨⟨rfl, True.intro⟩, rfl, fun eq => Bool.noConfusion eq⟩⟩
  have fixed : shiftedQ.Fixed shiftedQ.q2 := fun _ _ => Iff.rfl
  refine ⟨one, ?_, ?_, fixed, fun two => ((shiftedQ.modal_commitment rfl).mp two) fixed, ?_, ?_⟩
  · intro c d _ _ same
    change c = d at same
    rw [same]
  · intro align
    have bad : false = true := align false ⟨rfl, True.intro⟩ rfl rfl
    exact Bool.noConfusion bad
  · rintro ⟨_, w, _, ne, _⟩
    exact ne rfl
  · intro fact rep forced
    have here : fact shiftedQ.here := (rep true rfl).mp rfl
    have there := (forced false ⟨⟨rfl, True.intro⟩, rfl⟩).mpr here
    have bad : false = true := (rep false rfl).mpr there
    exact Bool.noConfusion bad

/-- One world, two centres. The location description either
    distinguishes them or leaves them indiscernible. -/
def indexical (distinguish : Bool) : Space Bool Unit Unit Unit Bool where
  actual := true
  base := fun _ => ()
  mark := fun c => distinguish && c
  shape := fun _ => ()
  filler := fun _ => ()
  minimal := fun _ => True
  minimalHere := True.intro
  experience := fun c _ => c = true

theorem indexical_test :
    (indexical true).One duplicate ∧ ¬ (indexical true).One demand ∧
    (indexical false).One demand ∧ ¬ (indexical false).LocatesQ ∧
    (∀ b, ¬ (indexical b).Two duplicate) := by
  refine ⟨⟨false, ⟨⟨rfl, rfl⟩, True.intro⟩, fun eq => Bool.noConfusion eq⟩, ?_,
    ⟨false, ((indexical false).primary_test _).mpr
      ⟨⟨rfl, True.intro⟩, rfl, fun eq => Bool.noConfusion eq⟩⟩, ?_, ?_⟩
  · rintro ⟨c, ok⟩
    obtain ⟨_, loc, no⟩ := ((indexical true).primary_test c).mp ok
    cases c
    · exact Bool.noConfusion loc
    · exact no rfl
  · intro locates
    have bad : false = true := (locates true false rfl rfl rfl).mp rfl
    exact Bool.noConfusion bad
  · rintro b ⟨w, ok⟩
    exact (((indexical b).secondary_test w).mp ok).2 rfl

def surplus : Space Bool Bool Unit Bool Unit :=
  { ordinary with minimal := fun w => w = true, minimalHere := rfl }

theorem totality_test :
    surplus.One withoutTotality ∧ ¬ surplus.One demand ∧
    surplus.Alignment ∧ surplus.Fixed surplus.q2 := by
  refine ⟨⟨false, ⟨⟨rfl, rfl⟩, rfl⟩, fun eq => Bool.noConfusion eq⟩,
    ?_, fun _ _ _ h => h, ?_⟩
  · rintro ⟨c, ok⟩
    obtain ⟨roles, _, absent⟩ := (surplus.primary_test c).mp ok
    exact absent roles.2
  · intro w full
    exact ⟨fun _ => rfl, fun _ => full.1.2⟩

/-- State explicitly the extra theses needed to read the modal verdict
    as a claim about philosophical doctrines. -/
theorem doctrine_reading (i : Inquiry H) (m : Space C W Shape Stuff Loc)
    (actual : m.q2 m.here) (think : i.Positive demand) (bridge : i.Realized m)
    (align : m.Alignment) (materialism russellian : Prop)
    (commitment : materialism → m.Fixed m.q2)
    (classification : m.RussellianPattern m.q2 → russellian) :
    ¬ materialism ∨ russellian := by
  rcases i.two_dimensional m actual think bridge align with h | h
  · exact .inl (fun physical => h.2 (commitment physical))
  · exact .inr (classification h)

end Reconstruction

end Philosophy.Arguments.Zombies
end
