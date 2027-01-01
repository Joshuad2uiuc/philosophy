module

public import Std

/-!
# Mackie and Walton — The logical problem of evil

Must a good agent prevent each harm it can prevent, even when avoiding one makes another
unavoidable?
-/

@[expose] public section
namespace Philosophy.Arguments.ProblemOfEvil

/-!
# The logical problem of evil

Part I embeds Walton's numbered first-order formulas in Lean. The only
constraint on the domain is nonemptiness. Parts II and III are additional
model-theoretic results. Part IV gives one explicit alternative reading of
goodness. No theorem about arbitrary interpretations assumes that reading.
-/

namespace Reconstruction

/-! ## I. Walton, Crítica 8(22), pp. 4–5, formulas (7)–(15) -/

structure Interpretation (D : Type) where
  inhabited : Nonempty D
  G : D → Prop
  O : D → Prop
  B : D → Prop
  C : D → D → Prop
  P : D → D → Prop

namespace Walton
variable {D : Type} (m : Interpretation D)

def p07 : Prop := ∀ x, m.G x → ∀ y, m.B y → m.C x y → m.P x y
def p08 : Prop := ∀ x, m.O x → ∀ y, m.C x y
def p09 : Prop := ∀ x, m.G x → m.O x → ∀ y, m.B y → m.P x y
def p10 : Prop := ∃ x, m.G x ∧ m.O x
def p11 (a : D) : Prop := ∀ y, m.B y → m.P a y
def p12 : Prop := (∃ x, ∀ y, m.B y → m.P x y) → ¬ ∃ z, m.B z
def p13 : Prop := ¬ ∃ z, m.B z
def p14 : Prop := ∃ z, m.B z
def p15 : Prop := ∀ x y, m.P x y → ¬ ∃ z, z = y

theorem step09 (h7 : p07 m) (h8 : p08 m) : p09 m :=
  fun x gx ox y by' => h7 x gx y by' (h8 x ox y)

-- The witness stays local. No name or choice function for God is assumed.
theorem step11 (h9 : p09 m) (h10 : p10 m) :
    ∃ a, (m.G a ∧ m.O a) ∧ p11 m a := by
  obtain ⟨a, ga, oa⟩ := h10
  exact ⟨a, ⟨ga, oa⟩, h9 a ga oa⟩

theorem step13 (h11 : ∃ a, (m.G a ∧ m.O a) ∧ p11 m a)
    (h12 : p12 m) : p13 m := by
  obtain ⟨a, _, allPrevented⟩ := h11
  exact h12 ⟨a, allPrevented⟩

theorem contradiction (h7 : p07 m) (h8 : p08 m) (h10 : p10 m)
    (h12 : p12 m) (h14 : p14 m) : False :=
  step13 m (step11 m (step09 m h7 h8) h10) h12 h14

-- In ordinary first-order logic with identity, Walton's proposed (15)
-- rules out every successful prevention, even of a non-bad object.
theorem formula15_iff_empty :
    p15 m ↔ ∀ x y, ¬ m.P x y :=
  ⟨fun h x y p => h x y p ⟨y, rfl⟩, fun h x y p => False.elim (h x y p)⟩

theorem formula15_implies12 (h : p15 m) : p12 m := by
  rintro ⟨x, allPrevented⟩ ⟨y, by'⟩
  exact (formula15_iff_empty m).mp h x y (allPrevented y by')

-- A direct account of the quantifier order in the bridge.
theorem bridge_iff :
    p12 m ↔ (p14 m → ∀ x, ∃ y, m.B y ∧ ¬ m.P x y) := by
  constructor
  · intro h evil x
    apply Classical.byContradiction
    intro noWitness
    apply h _ evil
    refine ⟨x, ?_⟩
    intro y by'
    exact Classical.byContradiction fun n => noWitness ⟨y, by', n⟩
  · rintro h ⟨x, allPrevented⟩ evil
    obtain ⟨y, by', noPrevention⟩ := h evil x
    exact noPrevention (allPrevented y by')

-- (12) does not by itself forbid prevention of an individual bad object.
def partialPrevention : Interpretation Bool where
  inhabited := ⟨false⟩
  G := fun _ => False
  O := fun _ => False
  B := fun _ => True
  C := fun _ _ => True
  P := fun _ y => y = true

theorem bridge_allows_partial :
    p12 partialPrevention ∧ p14 partialPrevention ∧
    (∃ x y, partialPrevention.B y ∧ partialPrevention.P x y) ∧
    ¬ p15 partialPrevention := by
  refine ⟨?_, ⟨false, True.intro⟩, ⟨false, true, True.intro, rfl⟩, ?_⟩
  · rintro ⟨_, allPrevented⟩ _
    exact Bool.noConfusion (allPrevented false True.intro)
  · intro h
    exact (formula15_iff_empty partialPrevention).mp h false true rfl

end Walton

/-! ## II. Complete truth-pattern classification and minimality -/

namespace Analysis
open Walton

-- Fields are in the printed order (7), (8), (10), (12), (14).
structure Profile where
  rule : Bool
  power : Bool
  being : Bool
  bridge : Bool
  evil : Bool
  deriving DecidableEq, Repr

def realizesProfile {D : Type} (m : Interpretation D) (s : Profile) : Prop :=
  (p07 m ↔ s.rule = true) ∧ (p08 m ↔ s.power = true) ∧
  (p10 m ↔ s.being = true) ∧ (p12 m ↔ s.bridge = true) ∧
  (p14 m ↔ s.evil = true)

def admissible (s : Profile) : Prop :=
  (s.evil = false → s.rule = true ∧ s.bridge = true) ∧
  ¬ (s.rule = true ∧ s.power = true ∧ s.being = true ∧
     s.bridge = true ∧ s.evil = true)

theorem necessary {D : Type} (m : Interpretation D) (s : Profile)
    (h : realizesProfile m s) : admissible s := by
  obtain ⟨h7, h8, h10, h12, h14⟩ := h
  constructor
  · intro none
    have clear : ¬ p14 m := fun e => Bool.noConfusion (none.symm.trans (h14.mp e))
    exact ⟨h7.mp (fun _ _ y b _ => False.elim (clear ⟨y, b⟩)),
           h12.mp (fun _ => clear)⟩
  · rintro ⟨r, p, b, k, e⟩
    exact contradiction m (h7.mpr r) (h8.mpr p) (h10.mpr b) (h12.mpr k) (h14.mpr e)

-- A uniform two-element construction. The good object is false.
-- Omnipotence belongs to that object iff the being bit is on.
-- The only candidate bad object is false. Persons and events need not be
-- disjoint in Walton's untyped language. Part IV separates them.
def realize (s : Profile) : Interpretation Bool where
  inhabited := ⟨false⟩
  G := fun x => x = false
  O := fun x => x = !s.being
  B := fun y => y = false ∧ s.evil = true
  C := fun x y =>
    if x = false ∧ y = false then s.rule = false ∨ (s.power = true ∧ s.being = true)
    else s.power = true
  P := fun x y =>
    y = false ∧ ((x = true ∧ s.bridge = false) ∨
      (x = false ∧ s.rule = true ∧ s.power = true ∧ s.being = true))

-- Each reduction below is a kernel-checked finite case split on the five
-- bits. The necessity direction above has no bound on domain size.
theorem sufficient (s : Profile) (ok : admissible s) : realizesProfile (realize s) s := by
  rcases s with ⟨r, p, b, k, e⟩
  cases r <;> cases p <;> cases b <;> cases k <;> cases e <;>
    simp [admissible, realizesProfile, realize, p07, p08, p10, p12, p14,
      Bool.forall_bool] at ok ⊢

theorem exact_profile (s : Profile) :
    (∃ (D : Type) (m : Interpretation D), realizesProfile m s) ↔ admissible s := by
  constructor
  · rintro ⟨_, m, h⟩
    exact necessary m s h
  · intro ok
    exact ⟨Bool, realize s, sufficient s ok⟩

-- A complete list of distinct, realizable premise profiles.
def vectors : List Profile :=
  [false, true].flatMap fun r => [false, true].flatMap fun p =>
  [false, true].flatMap fun b => [false, true].flatMap fun k =>
  [false, true].map fun e => ⟨r, p, b, k, e⟩

instance (s : Profile) : Decidable (admissible s) := by
  unfold admissible
  infer_instance

def realizable : List Profile := vectors.filter fun s => decide (admissible s)

theorem listed (s : Profile) :
    s ∈ realizable ↔ (∃ (D : Type) (m : Interpretation D), realizesProfile m s) := by
  have cover : s ∈ vectors := by
    rcases s with ⟨r, p, b, k, e⟩
    cases r <;> cases p <;> cases b <;> cases k <;> cases e <;> decide
  simp [realizable, cover, exact_profile]

theorem count : realizable.Nodup ∧ realizable.length = 19 := by
  decide

-- Two objects are sometimes required. In a singleton, failure of (7)
-- supplies a capability and thereby forces (8).
theorem singleton_bound {D : Type} [Subsingleton D] (m : Interpretation D)
    (badRule : ¬ p07 m) : p08 m := by
  intro x _ y
  apply Classical.byContradiction
  intro noCapability
  apply badRule
  intro a _ b _ capability
  have ca : a = x := Subsingleton.elim a x
  have cb : b = y := Subsingleton.elim b y
  subst a
  subst b
  exact False.elim (noCapability capability)

theorem two_are_needed :
    ∃ m : Interpretation Bool, ¬ p07 m ∧ ¬ p08 m := by
  let s : Profile := ⟨false, false, false, false, true⟩
  obtain ⟨h7, h8, _⟩ := sufficient s (by simp [admissible, s])
  exact ⟨realize s, fun h => Bool.noConfusion (h7.mp h),
    fun h => Bool.noConfusion (h8.mp h)⟩

inductive Label where
  | rule | power | being | bridge | evil
  deriving DecidableEq, Repr

def holds {D : Type} (m : Interpretation D) : Label → Prop
  | .rule => p07 m
  | .power => p08 m
  | .being => p10 m
  | .bridge => p12 m
  | .evil => p14 m

def withoutOne (i : Label) : Profile :=
  ⟨decide (i ≠ .rule), decide (i ≠ .power), decide (i ≠ .being),
   decide (i ≠ .bridge), decide (i ≠ .evil)⟩

theorem deletion (i : Label) : ∀ j, holds (realize (withoutOne i)) j ↔ i ≠ j := by
  obtain ⟨h7, h8, h10, h12, h14⟩ := sufficient (withoutOne i)
    (by cases i <;> simp [withoutOne, admissible])
  intro j
  cases j with
  | rule => simpa [holds, withoutOne] using h7
  | power => simpa [holds, withoutOne] using h8
  | being => simpa [holds, withoutOne] using h10
  | bridge => simpa [holds, withoutOne] using h12
  | evil => simpa [holds, withoutOne] using h14

theorem minimal (s : Label → Prop) :
    (∃ (D : Type) (m : Interpretation D), ∀ i, s i → holds m i) ↔
      (∃ i, ¬ s i) := by
  constructor
  · rintro ⟨_, m, h⟩
    apply Classical.not_forall.mp
    intro all
    exact contradiction m (h .rule (all .rule)) (h .power (all .power))
      (h .being (all .being)) (h .bridge (all .bridge)) (h .evil (all .evil))
  · rintro ⟨i, dropped⟩
    refine ⟨Bool, realize (withoutOne i), ?_⟩
    intro j hj
    exact (deletion i j).mpr (fun eq => dropped (eq.symm ▸ hj))

-- A robustness check addresses the freedom of the one-sorted language.
-- Agents and events are disjoint, and an actual prevention entails ability.
-- Capability on non-event targets is totalized for omnipotent agents.
structure Discipline {D : Type} (m : Interpretation D) (agent : D → Prop) : Prop where
  good : ∀ x, m.G x → agent x
  powerful : ∀ x, m.O x → agent x
  event : ∀ y, m.B y → ¬ agent y
  actor : ∀ x y, m.C x y → agent x
  agentSlot : ∀ x, m.O x → ∀ y, agent y → m.C x y
  success : ∀ x y, m.P x y → m.C x y ∧ ¬ agent y

theorem event_power {D : Type} {m : Interpretation D} {agent : D → Prop}
    (d : Discipline m agent) :
    p08 m ↔ (∀ x, m.O x → ∀ y, ¬ agent y → m.C x y) := by
  constructor
  · exact fun h x ox y _ => h x ox y
  · intro h x ox y
    by_cases a : agent y
    · exact d.agentSlot x ox y a
    · exact h x ox y a

-- The first bit is false for the two agents, true for the two events.
-- A failure of (8) is witnessed on the second event. All preventions
-- concern the first event, for which the preventing agent has ability.
def separated (s : Profile) : Interpretation (Bool × Bool) where
  inhabited := ⟨(false, false)⟩
  G := fun x => x = (false, false)
  O := fun x => x = (false, !s.being)
  B := fun y => y = (true, false) ∧ s.evil = true
  C := fun x y =>
    x.1 = false ∧ (y.1 = false ∨ (y.2 = true ∧ s.power = true) ∨
      (y.2 = false ∧ (x.2 = true ∨ s.rule = false ∨
        (s.power = true ∧ s.being = true))))
  P := fun x y =>
    x.1 = false ∧ y = (true, false) ∧ ((x.2 = true ∧ s.bridge = false) ∨
      (x.2 = false ∧ s.rule = true ∧ s.power = true ∧ s.being = true))

theorem separated_discipline (s : Profile) :
    Discipline (separated s) (fun x => x.1 = false) := by
  constructor
  · rintro _ rfl
    rfl
  · rintro _ rfl
    rfl
  · rintro _ ⟨rfl, _⟩
    exact fun h => Bool.noConfusion h
  · exact fun _ _ h => h.1
  · rintro _ rfl y agent
    exact ⟨rfl, Or.inl agent⟩
  · rintro x _ ⟨ax, rfl, did⟩
    refine ⟨⟨ax, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩, fun h => Bool.noConfusion h⟩
    rcases did with ⟨other, _⟩ | ⟨_, _, power, being⟩
    · exact Or.inl other
    · exact Or.inr (Or.inr ⟨power, being⟩)

theorem separated_profiles (s : Profile) (ok : admissible s) :
    realizesProfile (separated s) s := by
  rcases s with ⟨r, p, b, k, e⟩
  cases r <;> cases p <;> cases b <;> cases k <;> cases e <;>
    simp [admissible, realizesProfile, separated, p07, p08, p10, p12, p14,
      Bool.forall_bool] at ok ⊢

theorem separate_exact (s : Profile) :
    (∃ (D : Type) (m : Interpretation D) (agent : D → Prop),
      Discipline m agent ∧ realizesProfile m s) ↔ admissible s := by
  constructor
  · rintro ⟨_, m, _, _, h⟩
    exact necessary m s h
  · intro ok
    exact ⟨Bool × Bool, separated s, _, separated_discipline s, separated_profiles s ok⟩

def fourDistinct (D : Type) : Prop :=
  ∃ a b c d : D, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

-- Four objects are sometimes necessary with the added discipline. If all
-- three formulas fail, one agent can leave a harm while another prevents
-- it. Either a different event or a third agent must witness failure of (8).
theorem four_needed {D : Type} {m : Interpretation D} {agent : D → Prop}
    (d : Discipline m agent) (h7 : ¬ p07 m) (h8 : ¬ p08 m) (h12 : ¬ p12 m) :
    fourDistinct D := by
  have failure : ∃ x y, m.G x ∧ m.B y ∧ m.C x y ∧ ¬ m.P x y := by
    apply Classical.byContradiction
    intro none
    exact h7 fun x gx y by' c =>
      Classical.byContradiction fun np => none ⟨x, y, gx, by', c, np⟩
  have limit : ∃ u v, m.O u ∧ ¬ m.C u v := by
    apply Classical.byContradiction
    intro none
    exact h8 fun u ou v => Classical.byContradiction fun nc => none ⟨u, v, ou, nc⟩
  have all : ∃ z, p11 m z := by
    apply Classical.byContradiction
    intro none
    exact h12 fun prevents _ => none prevents
  obtain ⟨x, y, gx, by', can, left⟩ := failure
  obtain ⟨u, v, ou, unable⟩ := limit
  obtain ⟨z, prevents⟩ := all
  have did := prevents y by'
  have able := (d.success z y did).1
  have ax := d.good x gx
  have az := d.actor z y able
  have ny := d.event y by'
  have nv : ¬ agent v := fun av => unable (d.agentSlot u ou v av)
  have xz : x ≠ z := fun eq => left (eq.symm ▸ did)
  have xy : x ≠ y := fun eq => ny (eq ▸ ax)
  have zy : z ≠ y := fun eq => ny (eq ▸ az)
  by_cases eq : y = v
  · subst v
    exact ⟨x, z, y, u, xz, xy, fun e => unable (e ▸ can), zy,
      fun e => unable (e ▸ able), fun e => ny (e.symm ▸ d.powerful u ou)⟩
  · exact ⟨x, z, y, v, xz, xy, fun e => nv (e ▸ ax), zy, fun e => nv (e ▸ az), eq⟩

theorem four_attained :
    ∃ (m : Interpretation (Bool × Bool)) (agent : (Bool × Bool) → Prop),
      Discipline m agent ∧ ¬ p07 m ∧ ¬ p08 m ∧ ¬ p12 m := by
  let s : Profile := ⟨false, false, false, false, true⟩
  obtain ⟨h7, h8, _, h12, _⟩ := separated_profiles s (by simp [admissible, s])
  exact ⟨separated s, _, separated_discipline s, fun h => Bool.noConfusion (h7.mp h),
    fun h => Bool.noConfusion (h8.mp h), fun h => Bool.noConfusion (h12.mp h)⟩

end Analysis

/-! ## III. Bad possibilities and bad occurrences -/

namespace Occurrence
open Walton
variable {D : Type} (m : Interpretation D) (occurs : D → Prop)

-- Read m.B as a predicate of candidate harms. Restricting m.B to the
-- actual occurrences is a change of interpretation, not an inference.
def actual : Interpretation D :=
  { m with B := fun y => m.B y ∧ occurs y }

def success : Prop := ∀ x y, m.P x y → ¬ occurs y

-- The success of prevention now suffices for the bridge on actual bads.
theorem derived_bridge (s : success m occurs) : p12 (actual m occurs) := by
  rintro ⟨x, allPrevented⟩ ⟨y, bad, happened⟩
  exact s x y (allPrevented y ⟨bad, happened⟩) happened

-- Goodness here governs every potential harm, even if it never occurs.
theorem no_actual_harm (h7 : p07 m) (h8 : p08 m) (h10 : p10 m)
    (s : success m occurs) : p13 (actual m occurs) := by
  have restricted : p07 (actual m occurs) :=
    fun x gx y by' c => h7 x gx y by'.1 c
  exact step13 _ (step11 _ (step09 _ restricted h8) h10) (derived_bridge m occurs s)

-- false is the agent. true is a harmful event that is prevented.
def safe : Interpretation Bool where
  inhabited := ⟨false⟩
  G := fun x => x = false
  O := fun x => x = false
  B := fun y => y = true
  C := fun x _ => x = false
  P := fun x y => x = false ∧ y = true

def never : Bool → Prop := fun _ => False

theorem reading_gap :
    p07 safe ∧ p08 safe ∧ p10 safe ∧ p14 safe ∧ success safe never ∧
    ¬ p12 safe ∧ ¬ p15 safe ∧ p12 (actual safe never) ∧ p13 (actual safe never) := by
  have g : p07 safe := fun _ gx _ by' _ => ⟨gx, by'⟩
  have o : p08 safe := fun _ ox _ => ox
  have being : p10 safe := ⟨false, rfl, rfl⟩
  have harm : p14 safe := ⟨true, rfl⟩
  have s : success safe never := fun _ _ _ h => h
  exact ⟨g, o, being, harm, s,
    fun bridge => contradiction safe g o being bridge harm,
    fun h => (formula15_iff_empty safe).mp h false true ⟨rfl, rfl⟩,
    derived_bridge safe never s, no_actual_harm safe never g o being s⟩

end Occurrence

/-! ## IV. Individual powers, feasible combinations and goodness -/

namespace Choice
open Walton

-- A plan has a determinate outcome. Neither the set of plans nor the
-- set of candidate events needs to be finite.
structure Problem (A E : Type) where
  feasible : A → Prop
  selected : A
  allowed : feasible selected
  harmful : E → Prop
  occurs : A → E → Prop

variable {A E : Type} (c : Problem A E)

-- p causes no harms beyond q's harms.
def below (p q : A) : Prop :=
  ∀ e, c.harmful e → c.occurs p e → c.occurs q e

-- The selected plan is undominated by strict set inclusion of harms.
def efficient : Prop :=
  ∀ p, c.feasible p → below c p c.selected → below c c.selected p

def possible (e : E) : Prop := ∃ p, c.feasible p ∧ ¬ c.occurs p e
def pointwise : Prop := ∀ e, possible c e
def harmless (p : A) : Prop := ∀ e, c.harmful e → ¬ c.occurs p e
def joint : Prop := ∃ p, c.feasible p ∧ harmless c p

-- Ability to combine any two plans without adding a harm that either avoids.
def directed : Prop :=
  ∀ p q, c.feasible p → c.feasible q →
    ∃ r, c.feasible r ∧ below c r p ∧ below c r q

theorem attained (good : efficient c) :
    harmless c c.selected ↔ joint c := by
  constructor
  · exact fun h => ⟨c.selected, c.allowed, h⟩
  · rintro ⟨p, fp, clean⟩ e bad occurred
    have belowSelected : below c p c.selected :=
      fun x hx event => False.elim (clean x hx event)
    exact clean e bad (good p fp belowSelected e bad occurred)

-- With an undominated plan, pairwise combination suffices even on an
-- infinite domain. We need only compare the selected plan with one rival.
theorem combine (good : efficient c) (power : pointwise c) (mix : directed c) :
    harmless c c.selected := by
  intro e bad occurred
  obtain ⟨p, fp, avoids⟩ := power e
  obtain ⟨r, fr, rs, rp⟩ := mix c.selected p c.allowed fp
  exact avoids (rp e bad (good r fr rs e bad occurred))

-- The single individual none represents the agent, and some e represents
-- an event. Capability on the agent slot is totalized to true for this
-- agent, since (8) quantifies over the entire untyped domain.
-- Prevention requires that the event can happen under another feasible
-- plan and fails to happen under the selected plan.
def embed : Interpretation (Option E) where
  inhabited := ⟨none⟩
  G := fun x => x = none ∧ efficient c
  O := fun x => x = none
  B := fun y => match y with
    | none => False
    | some e => c.harmful e ∧ c.occurs c.selected e
  C := fun x y => x = none ∧ match y with
    | none => True
    | some e => possible c e
  P := fun x y => x = none ∧ match y with
    | none => False
    | some e => (∃ p, c.feasible p ∧ c.occurs p e) ∧ ¬ c.occurs c.selected e

theorem disciplined : Analysis.Discipline (embed c) (fun x => x = none) := by
  constructor
  · exact fun _ h => h.1
  · exact fun _ h => h
  · rintro y bad rfl
    exact bad
  · exact fun _ _ h => h.1
  · rintro x ox _ rfl
    exact ⟨ox, True.intro⟩
  · intro x y prevention
    cases y with
    | none => exact False.elim prevention.2
    | some e =>
      exact ⟨⟨prevention.1, c.selected, c.allowed, prevention.2.2⟩, fun h => nomatch h⟩

theorem power_iff : p08 (embed c) ↔ pointwise c := by
  constructor
  · exact fun h e => (h none rfl (some e)).2
  · intro power x ox y
    cases y with
    | none => exact ⟨ox, True.intro⟩
    | some e => exact ⟨ox, power e⟩

theorem being_iff : p10 (embed c) ↔ efficient c := by
  constructor
  · rintro ⟨_, g, _⟩
    exact g.2
  · exact fun h => ⟨none, ⟨rfl, h⟩, rfl⟩

theorem bridge : p12 (embed c) := by
  rintro ⟨x, prevents⟩ ⟨y, bad⟩
  cases y with
  | none => exact bad
  | some e => exact (prevents (some e) bad).2.2 bad.2

theorem evil_iff :
    p14 (embed c) ↔ ∃ e, c.harmful e ∧ c.occurs c.selected e := by
  constructor
  · rintro ⟨y, bad⟩
    cases y with
    | none => exact False.elim bad
    | some e => exact ⟨e, bad⟩
  · rintro ⟨e, bad⟩
    exact ⟨some e, bad⟩

-- Under this interpretation, assuming power and undominated goodness,
-- Walton's (7) holds exactly when a jointly harmless plan is feasible.
theorem rule_iff_joint (good : efficient c) (power : pointwise c) :
    p07 (embed c) ↔ joint c := by
  constructor
  · intro rule
    apply (attained c good).mp
    intro e bad occurs
    exact contradiction _ rule ((power_iff c).mpr power) ((being_iff c).mpr good)
      (bridge c) ((evil_iff c).mpr ⟨e, bad, occurs⟩)
  · intro clean x _ y bad _
    obtain ⟨e, he, happened⟩ := (evil_iff c).mp ⟨y, bad⟩
    exact False.elim ((attained c good).mpr clean e he happened)

-- In this plan model, directedness and joint feasibility coincide when
-- individual ability and an undominated choice are already in place.
theorem joint_iff_directed (good : efficient c) (power : pointwise c) :
    joint c ↔ directed c := by
  constructor
  · rintro ⟨r, fr, clean⟩ _ _ _ _
    exact ⟨r, fr, fun e he o => False.elim (clean e he o),
      fun e he o => False.elim (clean e he o)⟩
  · exact fun mix => ⟨c.selected, c.allowed, combine c good power mix⟩

-- Keep the same plan, powers, actor, and prevention relation but include
-- every feasible harmful occurrence in B, even ones actually prevented.
def candidates : Interpretation (Option E) :=
  { embed c with B := fun y => match y with
    | none => False
    | some e => c.harmful e ∧ ∃ p, c.feasible p ∧ c.occurs p e }

-- These two identities hold even if the plan is dominated, or the agent
-- lacks individual powers. The quantifier over candidates matters for
-- (12) and (14), but the prevention condition already handles avoided harms.
theorem same_rule : p07 (embed c) ↔ p07 (candidates c) := by
  constructor
  · intro rule x gx y bad cap
    cases y with
    | none => exact False.elim bad
    | some e =>
      refine ⟨gx.1, bad.2, ?_⟩
      intro occurred
      exact (rule x gx (some e) ⟨bad.1, occurred⟩ cap).2.2 occurred
  · intro rule x gx y bad cap
    cases y with
    | none => exact False.elim bad
    | some e =>
      exact rule x gx (some e) ⟨bad.1, c.selected, c.allowed, bad.2⟩ cap

theorem candidate_bridge_iff :
    p12 (candidates c) ↔ (p13 (embed c) → p13 (candidates c)) := by
  constructor
  · intro h noActual
    apply h
    refine ⟨none, ?_⟩
    intro y bad
    cases y with
    | none => exact False.elim bad
    | some e =>
      exact ⟨rfl, bad.2, fun occurrence => noActual ⟨some e, bad.1, occurrence⟩⟩
  · rintro h ⟨x, prevents⟩
    apply h
    rintro ⟨y, bad⟩
    cases y with
    | none => exact bad
    | some e =>
      exact (prevents (some e) ⟨bad.1, c.selected, c.allowed, bad.2⟩).2.2 bad.2

-- With this reading, (7) can be satisfied by active prevention of
-- genuinely possible harms. The equivalence does not rely on (12).
theorem candidate_rule (good : efficient c) (power : pointwise c) :
    p07 (candidates c) ↔ joint c := by
  constructor
  · intro h
    refine ⟨c.selected, c.allowed, ?_⟩
    intro e bad actual
    have prevented := h none ⟨rfl, good⟩ (some e)
      ⟨bad, c.selected, c.allowed, actual⟩ ⟨rfl, power e⟩
    exact prevented.2.2 actual
  · intro clean x gx y bad _
    cases y with
    | none => exact False.elim bad
    | some e => exact ⟨gx.1, bad.2, (attained c good).mpr clean e bad.1⟩

-- If any bad event is possible, the candidate reading makes (12)
-- incompatible with the feasibility of a harmless plan under efficiency.
theorem candidate_bridge (good : efficient c) (potential : p14 (candidates c)) :
    p12 (candidates c) ↔ ¬ joint c := by
  constructor
  · intro bridge' clean
    apply bridge' _ potential
    refine ⟨none, ?_⟩
    intro y bad
    cases y with
    | none => exact False.elim bad
    | some e => exact ⟨rfl, bad.2, (attained c good).mpr clean e bad.1⟩
  · rintro noJoint ⟨x, allPrevented⟩ _
    apply noJoint
    refine ⟨c.selected, c.allowed, ?_⟩
    intro e bad actual
    exact (allPrevented (some e) ⟨bad, c.selected, c.allowed, actual⟩).2.2 actual

-- A concrete control. The selected plan avoids the one event, which the
-- rival plan would have caused. Changing B alone flips both (12) and (14).
def rescue : Problem Bool Unit where
  feasible := fun _ => True
  selected := false
  allowed := True.intro
  harmful := fun _ => True
  occurs := fun p _ => p = true

theorem reading_control :
    p07 (embed rescue) ∧ p07 (candidates rescue) ∧
    p08 (embed rescue) ∧ p10 (embed rescue) ∧
    p12 (embed rescue) ∧ ¬ p12 (candidates rescue) ∧
    p13 (embed rescue) ∧ p14 (candidates rescue) ∧
    (candidates rescue).B (some ()) ∧ (candidates rescue).P none (some ()) := by
  have clean : harmless rescue rescue.selected := fun _ _ h => Bool.noConfusion h
  have good : efficient rescue := fun _ _ _ e harm h => False.elim (clean e harm h)
  have power : pointwise rescue :=
    fun _ => ⟨false, True.intro, fun h => Bool.noConfusion h⟩
  have joint' := (attained rescue good).mp clean
  have bad : (candidates rescue).B (some ()) := ⟨True.intro, true, True.intro, rfl⟩
  have potential : p14 (candidates rescue) := ⟨some (), bad⟩
  have rule := (candidate_rule rescue good power).mpr joint'
  refine ⟨(rule_iff_joint rescue good power).mpr joint', rule,
    (power_iff rescue).mpr power, (being_iff rescue).mpr good, bridge rescue,
    fun h => (candidate_bridge rescue good potential).mp h joint', ?_, potential,
    bad, rule none ⟨rfl, good⟩ (some ()) bad ⟨rfl, power ()⟩⟩
  intro someBad
  obtain ⟨e, harm, happened⟩ := (evil_iff rescue).mp someBad
  exact clean e harm happened

-- The two singleton plans each incur one different harm. A third plan
-- incurs both, so efficiency makes a real choice among feasible plans.
def tradeoff : Problem (Option Bool) Bool where
  feasible := fun _ => True
  selected := some false
  allowed := True.intro
  harmful := fun _ => True
  occurs := fun p e => match p with
    | none => True
    | some j => e = j

theorem tradeoff_good : efficient tradeoff := by
  intro p _ sub
  cases p with
  | none => exact fun _ _ _ => True.intro
  | some j =>
    have forced : j = false := sub j True.intro rfl
    subst j
    exact fun _ _ h => h

theorem tradeoff_power : pointwise tradeoff := by
  intro e
  refine ⟨some (!e), True.intro, ?_⟩
  cases e <;> exact fun h => Bool.noConfusion h

theorem tradeoff_no_joint : ¬ joint tradeoff := by
  rintro ⟨p, _, clean⟩
  cases p with
  | none => exact clean false True.intro True.intro
  | some j => exact clean j True.intro rfl

theorem strictly_worse_rival :
    tradeoff.feasible none ∧ below tradeoff tradeoff.selected none ∧
    ¬ below tradeoff none tradeoff.selected := by
  exact ⟨True.intro, (fun _ _ _ => True.intro),
    fun h => Bool.noConfusion (h true True.intro True.intro)⟩

theorem countermodel :
    ¬ p07 (embed tradeoff) ∧ p08 (embed tradeoff) ∧ p10 (embed tradeoff) ∧
    p12 (embed tradeoff) ∧ p14 (embed tradeoff) ∧
    (embed tradeoff).P none (some true) ∧ ¬ directed tradeoff := by
  exact ⟨fun rule => tradeoff_no_joint
      ((rule_iff_joint tradeoff tradeoff_good tradeoff_power).mp rule),
    (power_iff tradeoff).mpr tradeoff_power, (being_iff tradeoff).mpr tradeoff_good,
    bridge tradeoff, (evil_iff tradeoff).mpr ⟨false, True.intro, rfl⟩,
    ⟨rfl, ⟨none, True.intro, True.intro⟩, fun h => Bool.noConfusion h⟩,
    fun mix => tradeoff_no_joint
      ((joint_iff_directed tradeoff tradeoff_good tradeoff_power).mpr mix)⟩

-- In the absence of an optimal plan, pointwise ability and pairwise
-- combination still suffice for every finite collection of harms.
theorem finite_avoidance (power : pointwise c) (mix : directed c) (events : List E) :
    ∃ p, c.feasible p ∧ ∀ e ∈ events, c.harmful e → ¬ c.occurs p e := by
  induction events with
  | nil => exact ⟨c.selected, c.allowed, fun e member => False.elim (List.not_mem_nil member)⟩
  | cons first rest ih =>
    obtain ⟨p, fp, free⟩ := ih
    obtain ⟨q, fq, firstFree⟩ := power first
    obtain ⟨r, fr, rp, rq⟩ := mix p q fp fq
    refine ⟨r, fr, ?_⟩
    intro e member harm occurred
    rcases List.mem_cons.mp member with eq | member
    · subst e
      exact firstFree (rq first harm occurred)
    · exact free e member harm (rp e harm occurred)

-- Plan n moves the onset of harms out to n. Every finite menu of events
-- can be avoided together, but each plan leaves infinitely many harms.
def tail : Problem Nat Nat where
  feasible := fun _ => True
  selected := 0
  allowed := True.intro
  harmful := fun _ => True
  occurs := fun p e => p ≤ e

theorem tail_power : pointwise tail :=
  fun e => ⟨e + 1, True.intro, Nat.not_succ_le_self e⟩

theorem tail_directed : directed tail := by
  intro p q _ _
  exact ⟨max p q, True.intro,
    fun _ _ h => Nat.le_trans (Nat.le_max_left p q) h,
    fun _ _ h => Nat.le_trans (Nat.le_max_right p q) h⟩

theorem tail_no_joint : ¬ joint tail := by
  rintro ⟨p, _, harmlessPlan⟩
  exact harmlessPlan p True.intro (Nat.le_refl p)

theorem tail_dominated (p : Nat) :
    tail.feasible (p + 1) ∧ below tail (p + 1) p ∧ ¬ below tail p (p + 1) :=
  ⟨True.intro, fun _ _ h => Nat.le_trans (Nat.le_succ p) h,
    fun h => Nat.not_succ_le_self p (h p True.intro (Nat.le_refl p))⟩

theorem finite_gap :
    (∀ events : List Nat, ∃ p, tail.feasible p ∧
      ∀ e ∈ events, tail.harmful e → ¬ tail.occurs p e) ∧
      ¬ joint tail ∧ ¬ efficient tail := by
  refine ⟨finite_avoidance tail tail_power tail_directed, tail_no_joint, ?_⟩
  intro good
  exact tail_no_joint ((joint_iff_directed tail good tail_power).mpr tail_directed)

end Choice

/-! ## V. A checkable first-order derivation

A shallow embedding alone gives semantic consequence. To check the claim
about first-order reasoning independently, here are object formulas and a
small natural deduction fragment. Variables are elements of V. The newest
bound variable is none in Option V, and older variables are shifted by some.
The quantifier rules make the freshness conditions structural.
-/

namespace Deduction

inductive Formula : Type → Type 1 where
  | g {V : Type} : V → Formula V
  | o {V : Type} : V → Formula V
  | b {V : Type} : V → Formula V
  | c {V : Type} : V → V → Formula V
  | p {V : Type} : V → V → Formula V
  | bot {V : Type} : Formula V
  | conj {V : Type} : Formula V → Formula V → Formula V
  | imp {V : Type} : Formula V → Formula V → Formula V
  | all {V : Type} : Formula (Option V) → Formula V
  | ex {V : Type} : Formula (Option V) → Formula V

open Formula
variable {V W D : Type}

def extend (ρ : V → D) (a : D) : Option V → D
  | none => a
  | some x => ρ x

def rename {V W : Type} (f : V → W) : Formula V → Formula W
  | .g x => g (f x)
  | .o x => o (f x)
  | .b x => b (f x)
  | .c x y => c (f x) (f y)
  | .p x y => p (f x) (f y)
  | .bot => bot
  | .conj q r => conj (rename f q) (rename f r)
  | .imp q r => imp (rename f q) (rename f r)
  | .all q => all (rename (Option.map f) q)
  | .ex q => ex (rename (Option.map f) q)

def eval (m : Interpretation D) {V : Type} (ρ : V → D) : Formula V → Prop
  | .g x => m.G (ρ x)
  | .o x => m.O (ρ x)
  | .b x => m.B (ρ x)
  | .c x y => m.C (ρ x) (ρ y)
  | .p x y => m.P (ρ x) (ρ y)
  | .bot => False
  | .conj q r => eval m ρ q ∧ eval m ρ r
  | .imp q r => eval m ρ q → eval m ρ r
  | .all q => ∀ a, eval m (extend ρ a) q
  | .ex q => ∃ a, eval m (extend ρ a) q

theorem rename_under (m : Interpretation D) (q : Formula V) (f : V → W)
    (ρ : W → D) (τ : V → D) (agree : ∀ x, ρ (f x) = τ x) :
    eval m ρ (rename f q) ↔ eval m τ q := by
  induction q generalizing W with
  | g x =>
    change m.G (ρ (f x)) ↔ m.G (τ x)
    rw [agree]
  | o x =>
    change m.O (ρ (f x)) ↔ m.O (τ x)
    rw [agree]
  | b x =>
    change m.B (ρ (f x)) ↔ m.B (τ x)
    rw [agree]
  | c x y =>
    change m.C (ρ (f x)) (ρ (f y)) ↔ m.C (τ x) (τ y)
    rw [agree, agree]
  | p x y =>
    change m.P (ρ (f x)) (ρ (f y)) ↔ m.P (τ x) (τ y)
    rw [agree, agree]
  | bot => rfl
  | conj q r iq ir => exact and_congr (iq f ρ τ agree) (ir f ρ τ agree)
  | imp q r iq ir => exact imp_congr (iq f ρ τ agree) (ir f ρ τ agree)
  | all q ih =>
    apply forall_congr'
    intro a
    refine ih (Option.map f) (extend ρ a) (extend τ a) ?_
    intro v
    cases v with
    | none => rfl
    | some x => exact agree x
  | ex q ih =>
    apply exists_congr
    intro a
    refine ih (Option.map f) (extend ρ a) (extend τ a) ?_
    intro v
    cases v with
    | none => rfl
    | some x => exact agree x

theorem eval_rename (m : Interpretation D) (q : Formula V) (f : V → W) (ρ : W → D) :
    eval m ρ (rename f q) ↔ eval m (ρ ∘ f) q :=
  rename_under m q f ρ (ρ ∘ f) fun _ => rfl

def shift (q : Formula V) : Formula (Option V) := rename some q
def instantiate (x : V) (q : Formula (Option V)) : Formula V := rename (extend id x) q
def liftCtx (Γ : List (Formula V)) : List (Formula (Option V)) := Γ.map shift

theorem eval_shift (m : Interpretation D) (ρ : V → D) (q : Formula V) (a : D) :
    eval m (extend ρ a) (shift q) ↔ eval m ρ q :=
  eval_rename m q some (extend ρ a)

theorem eval_instantiate (m : Interpretation D) (ρ : V → D) (x : V)
    (q : Formula (Option V)) :
    eval m ρ (instantiate x q) ↔ eval m (extend ρ (ρ x)) q := by
  refine rename_under m q (extend id x) ρ (extend ρ (ρ x)) ?_
  intro v
  cases v <;> rfl

def accepts (m : Interpretation D) (ρ : V → D) (Γ : List (Formula V)) : Prop :=
  ∀ q ∈ Γ, eval m ρ q

theorem add_assumption {m : Interpretation D} {ρ : V → D}
    {Γ : List (Formula V)} {q : Formula V} (h : accepts m ρ Γ) (hq : eval m ρ q) :
    accepts m ρ (q :: Γ) := by
  intro r mem
  cases mem with
  | head => exact hq
  | tail _ mem' => exact h r mem'

theorem shift_member {Γ : List (Formula V)} {q : Formula V} (h : q ∈ Γ) :
    shift q ∈ liftCtx Γ := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem accept_fresh {m : Interpretation D} {ρ : V → D}
    {Γ : List (Formula V)} (h : accepts m ρ Γ) (a : D) :
    accepts m (extend ρ a) (liftCtx Γ) := by
  induction Γ with
  | nil =>
    intro _ mem
    cases mem
  | cons q rest ih =>
    apply add_assumption
    · exact ih (fun _ mem => h _ (.tail _ mem))
    · exact (eval_shift m ρ q a).mpr (h q (.head _))

-- Only the structural and logical rules needed here are present.
inductive Derives : {V : Type} → List (Formula V) → Formula V → Type 1 where
  | hyp {V : Type} {Γ : List (Formula V)} {q : Formula V} :
      q ∈ Γ → Derives Γ q
  | add {V : Type} {Γ : List (Formula V)} {q : Formula V} (r : Formula V) :
      Derives Γ q → Derives (r :: Γ) q
  | fresh {V : Type} {Γ : List (Formula V)} {q : Formula V} :
      Derives Γ q → Derives (liftCtx Γ) (shift q)
  | left {V : Type} {Γ : List (Formula V)} {q r : Formula V} :
      Derives Γ (conj q r) → Derives Γ q
  | right {V : Type} {Γ : List (Formula V)} {q r : Formula V} :
      Derives Γ (conj q r) → Derives Γ r
  | impI {V : Type} {Γ : List (Formula V)} {q r : Formula V} :
      Derives (q :: Γ) r → Derives Γ (imp q r)
  | mp {V : Type} {Γ : List (Formula V)} {q r : Formula V} :
      Derives Γ (imp q r) → Derives Γ q → Derives Γ r
  | allI {V : Type} {Γ : List (Formula V)} {q : Formula (Option V)} :
      Derives (liftCtx Γ) q → Derives Γ (all q)
  | allE {V : Type} {Γ : List (Formula V)} {q : Formula (Option V)} (x : V) :
      Derives Γ (all q) → Derives Γ (instantiate x q)
  | exI {V : Type} {Γ : List (Formula V)} {q : Formula (Option V)} (x : V) :
      Derives Γ (instantiate x q) → Derives Γ (ex q)
  | exE {V : Type} {Γ : List (Formula V)} {q : Formula (Option V)} {r : Formula V} :
      Derives Γ (ex q) → Derives (q :: liftCtx Γ) (shift r) → Derives Γ r

theorem sound (m : Interpretation D) {Γ : List (Formula V)} {q : Formula V}
    (tree : Derives Γ q) (ρ : V → D) (h : accepts m ρ Γ) : eval m ρ q := by
  induction tree with
  | hyp mem => exact h _ mem
  | add _ _ ih => exact ih ρ (fun _ mem => h _ (List.mem_cons_of_mem _ mem))
  | fresh _ ih =>
    refine (eval_rename m _ some ρ).mpr (ih (ρ ∘ some) ?_)
    intro r mem
    exact (eval_rename m r some ρ).mp
      (h (shift r) (shift_member mem))
  | left _ ih => exact (ih ρ h).1
  | right _ ih => exact (ih ρ h).2
  | impI _ ih => exact fun a => ih ρ (add_assumption h a)
  | mp _ _ ih ip => exact ih ρ h (ip ρ h)
  | allI _ ih => exact fun a => ih (extend ρ a) (accept_fresh h a)
  | allE x _ ih => exact (eval_instantiate m ρ x _).mpr (ih ρ h (ρ x))
  | exI x _ ih => exact ⟨ρ x, (eval_instantiate m ρ x _).mp (ih ρ h)⟩
  | exE _ _ ih ip =>
    obtain ⟨a, witness⟩ := ih ρ h
    exact (eval_shift m ρ _ a).mp
      (ip (extend ρ a) (add_assumption (accept_fresh h a) witness))

-- Re-enter the printed formulas as syntax. Negation is implication to bot.
def f07 (V : Type) : Formula V :=
  all (imp (g none) (all (imp (b none)
    (imp (c (some none) none) (p (some none) none)))))
def f08 (V : Type) : Formula V :=
  all (imp (o none) (all (c (some none) none)))
def f11 (x : V) : Formula V := all (imp (b none) (p (some x) none))
def f09 (V : Type) : Formula V := all (imp (g none) (imp (o none) (f11 none)))
def f10 (V : Type) : Formula V := ex (conj (g none) (o none))
def f14 (V : Type) : Formula V := ex (b none)
def f13 (V : Type) : Formula V := imp (f14 V) bot
def f12 (V : Type) : Formula V := imp (ex (f11 none)) (f13 V)

-- This checks that the two embeddings agree in every interpretation.
theorem correspondence (m : Interpretation D) (ρ : V → D) :
    (eval m ρ (f07 V) ↔ Walton.p07 m) ∧
    (eval m ρ (f08 V) ↔ Walton.p08 m) ∧
    (eval m ρ (f09 V) ↔ Walton.p09 m) ∧
    (eval m ρ (f10 V) ↔ Walton.p10 m) ∧
    (∀ x, eval m ρ (f11 x) ↔ Walton.p11 m (ρ x)) ∧
    (eval m ρ (f12 V) ↔ Walton.p12 m) ∧
    (eval m ρ (f13 V) ↔ Walton.p13 m) ∧
    (eval m ρ (f14 V) ↔ Walton.p14 m) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, fun _ => Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

variable {Γ : List (Formula V)}

-- Under G(x), O(x) and B(y), apply the two universal premises at x, y.
def derive09 (h7 : Derives Γ (f07 V)) (h8 : Derives Γ (f08 V)) :
    Derives Γ (f09 V) := by
  let atX := o none :: g none :: liftCtx Γ
  have gx : Derives atX (g none) := .hyp (.tail _ (.head _))
  have ox : Derives atX (o none) := .hyp List.mem_cons_self
  have rule : Derives atX (f07 (Option V)) := .add _ (.add _ (.fresh h7))
  have power : Derives atX (f08 (Option V)) := .add _ (.add _ (.fresh h8))
  have law : Derives atX (all (imp (b none)
      (imp (c (some none) none) (p (some none) none)))) := .mp (.allE none rule) gx
  have can : Derives atX (all (c (some none) none)) := .mp (.allE none power) ox
  let atY := b none :: liftCtx atX
  have by' : Derives atY (b none) := .hyp List.mem_cons_self
  have lawY : Derives atY (imp (b none)
      (imp (c (some none) none) (p (some none) none))) :=
    .allE none (.add _ (.fresh law))
  have canY : Derives atY (c (some none) none) := .allE none (.add _ (.fresh can))
  have did : Derives atY (p (some none) none) := .mp (.mp lawY by') canY
  exact .allI (.impI (.impI (.allI (.impI did))))

-- Use the fresh existential witness only inside its elimination branch.
def deriveWitness (h9 : Derives Γ (f09 V)) (h10 : Derives Γ (f10 V)) :
    Derives Γ (ex (f11 none)) := by
  let branch := conj (g none) (o none) :: liftCtx Γ
  have both : Derives branch (conj (g none) (o none)) := .hyp List.mem_cons_self
  have rule : Derives branch (f09 (Option V)) := .add _ (.fresh h9)
  have prevents : Derives branch (f11 none) :=
    .mp (.mp (.allE none rule) (.left both)) (.right both)
  exact .exE h10 (.exI none prevents)

def premises (V : Type) : List (Formula V) := [f07 V, f08 V, f10 V, f12 V, f14 V]

-- A closed tree with exactly the five named premises. Empty is the type
-- of free variables, unrelated to the domain of interpretation.
def certificate : Derives (premises Empty) bot := by
  have h7 : Derives (premises Empty) (f07 Empty) := .hyp (.head _)
  have h8 : Derives (premises Empty) (f08 Empty) := .hyp (.tail _ (.head _))
  have h10 : Derives (premises Empty) (f10 Empty) := .hyp (.tail _ (.tail _ (.head _)))
  have h12 : Derives (premises Empty) (f12 Empty) := .hyp (.tail _ (.tail _ (.tail _ (.head _))))
  have h14 : Derives (premises Empty) (f14 Empty) := .hyp (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact .mp (.mp h12 (deriveWitness (derive09 h7 h8) h10)) h14

theorem by_certificate (m : Interpretation D)
    (h7 : Walton.p07 m) (h8 : Walton.p08 m) (h10 : Walton.p10 m)
    (h12 : Walton.p12 m) (h14 : Walton.p14 m) : False := by
  refine sound m certificate Empty.elim ?_
  exact add_assumption (add_assumption (add_assumption (add_assumption
    (add_assumption (fun _ mem => nomatch mem) h14) h12) h10) h8) h7

end Deduction
end Reconstruction

end Philosophy.Arguments.ProblemOfEvil
end
