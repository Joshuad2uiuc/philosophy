module

public import Std

/-!
# Leibniz on compatibility

Ens perfectissimum existit (1676), A VI,3 no. 80, pp. 575–577.
https://monadica.org/t/2183-de-summa-rerum-piece-24-ens-perfectissimum

A semantic reconstruction. W indexes candidate situations including actuality.
D is a fixed domain of candidates with world-relative presence. Q indexes
qualities. Joint compatibility requires one present bearer at one situation.
No assumption that every conceivable description has a bearer is built in.
-/

@[expose] public section
namespace Philosophy.Arguments.DivineExistence.Leibniz

structure Frame (W D Q : Type) where
  here : W
  present : W → D → Prop
  has : Q → W → D → Prop
  positive : Q → Prop
  unlimited : Q → Prop
  decomposes : Q → Prop
  opposed : Q → Q → Prop
  existence : Q

variable {W D Q : Type} (m : Frame W D Q)

def perfection (q : Q) : Prop :=
  m.positive q ∧ m.unlimited q ∧ ¬m.decomposes q

def bears (S : Q → Prop) (w : W) (x : D) : Prop :=
  m.present w x ∧ ∀ q, S q → m.has q w x

def compatible (S : Q → Prop) : Prop := ∃ w x, bears m S w x

def actual : Prop := ∃ x, bears m (perfection m) m.here x

-- Proposed immediate conflicts are primitive oppositions within the family.
-- Analytic conflicts must allow a first decomposition of one of its terms.
-- Exhaustiveness is a substantive assumption, even for infinite families.
def analysis : Prop :=
  ∀ S, ¬compatible m S →
    (∃ a b, S a ∧ S b ∧ m.opposed a b) ∨ (∃ a, S a ∧ m.decomposes a)

def noOpposedPositives : Prop :=
  ∀ a b, m.positive a → m.positive b → ¬m.opposed a b

theorem joint_possibility (test : analysis m) (pos : noOpposedPositives m)
    (S : Q → Prop) (only : ∀ q, S q → perfection m q) : compatible m S := by
  apply Classical.byContradiction
  intro incompatible
  rcases test S incompatible with ⟨a, b, ha, hb, opp⟩ | ⟨a, ha, parts⟩
  · exact pos a b (only a ha).1 (only b hb).1 opp
  · exact (only a ha).2.2 parts

-- Pairwise compatibility is a consequence. It is not used to prove joint possibility.
def pairwise : Prop :=
  ∀ a b, perfection m a → perfection m b → compatible m (fun q => q = a ∨ q = b)

theorem pairwise_of_analysis (test : analysis m) (pos : noOpposedPositives m) : pairwise m := by
  intro a b ha hb
  apply joint_possibility m test pos
  intro q h
  rcases h with rfl | rfl
  · exact ha
  · exact hb

-- Modern reading of the disputed Cartesian step. The existence quality must
-- guarantee actual presence. Ordinary existence at the witnessing world need
-- not do this. A second premise preserves perfections of a bearer across
-- worlds where the same candidate exists. Neither rule is a theorem of logic.
def existenceBridge : Prop :=
  ∀ w x, m.present w x → m.has m.existence w x → m.present m.here x

def stability : Prop :=
  ∀ q w x, perfection m q → m.present w x → m.present m.here x →
    m.has q w x → m.has q m.here x

theorem actual_of_compatible (ep : perfection m m.existence) (bridge : existenceBridge m)
    (stable : stability m) (possible : compatible m (perfection m)) : actual m := by
  obtain ⟨w, x, lives, all⟩ := possible
  have here := bridge w x lives (all m.existence ep)
  exact ⟨x, here, fun q h => stable q w x h lives here (all q h)⟩

theorem actual_of_analysis (test : analysis m) (pos : noOpposedPositives m)
    (ep : perfection m m.existence) (bridge : existenceBridge m)
    (stable : stability m) : actual m :=
  actual_of_compatible m ep bridge stable (joint_possibility m test pos (perfection m) (fun _ h => h))

-- Two worlds, two candidates, three distinct qualities. Candidate false
-- always exists. Candidate true alone has wisdom and is present in the
-- alternative world. The switch lets that candidate also exist here.
inductive Quality where
  | being | wisdom | ignorance
  deriving DecidableEq

open Quality

def live (keep w x : Bool) : Prop := x = false ∨ w = true ∨ keep = true

def exampleFrame (keep : Bool) : Frame Bool Bool Quality where
  here := false
  present := live keep
  has := fun q w x => match q with
    | being => live keep w x
    | wisdom => x = true
    | ignorance => x = false
  positive := fun q => q ≠ ignorance
  unlimited := fun _ => True
  decomposes := fun _ => False
  opposed := fun a b => (a = wisdom ∧ b = ignorance) ∨ (a = ignorance ∧ b = wisdom)
  existence := being

-- This verifies analysis over all collections. If wisdom and ignorance
-- are not both required, one of the two candidates works at world true.
theorem example_analysis (k : Bool) : analysis (exampleFrame k) := by
  intro S impossible
  by_cases hw : S wisdom
  · by_cases hi : S ignorance
    · exact .inl ⟨wisdom, ignorance, hw, hi, .inl ⟨rfl, rfl⟩⟩
    · apply impossible.elim
      refine ⟨true, true, .inr (.inl rfl), ?_⟩
      intro q h
      cases q with
      | being => exact .inr (.inl rfl)
      | wisdom => rfl
      | ignorance => exact (hi h).elim
  · apply impossible.elim
    refine ⟨true, false, .inl rfl, ?_⟩
    intro q h
    cases q with
    | being => exact .inl rfl
    | wisdom => exact (hw h).elim
    | ignorance => rfl

theorem example_shared_premises (k : Bool) :
    noOpposedPositives (exampleFrame k) ∧ perfection (exampleFrame k) being ∧
    stability (exampleFrame k) := by
  refine ⟨?_, ⟨(by intro e; cases e), trivial, id⟩, ?_⟩
  · intro a b ha hb h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hb h
    · exact ha h
  · intro q w x _ _ here has
    cases q with
    | being => exact here
    | wisdom => exact has
    | ignorance => exact has

def assumptions (f : Frame W D Q) : Prop :=
  analysis f ∧ noOpposedPositives f ∧ perfection f f.existence ∧
  existenceBridge f ∧ stability f

-- The assumption set has a model. A real conflict exists between wisdom
-- and ignorance, and the nonwise candidate does not have all perfections.
theorem joint_model : assumptions (exampleFrame true) ∧ actual (exampleFrame true) ∧
    ¬compatible (exampleFrame true) (fun q => q = wisdom ∨ q = ignorance) := by
  obtain ⟨pos, ep, stable⟩ := example_shared_premises true
  have test := example_analysis true
  have bridge : existenceBridge (exampleFrame true) := fun _ _ _ _ => .inr (.inr rfl)
  refine ⟨⟨test, pos, ep, bridge, stable⟩, actual_of_analysis _ test pos ep bridge stable, ?_⟩
  rintro ⟨_, x, _, h⟩
  have yes : x = true := h wisdom (.inl rfl)
  have no : x = false := h ignorance (.inr rfl)
  exact Bool.noConfusion (yes.symm.trans no)

-- Ordinary world-relative existence leaves every other premise intact.
-- Here the only actual candidate is unwise. All perfections can still
-- coexist, so the first half of the argument survives.
theorem countermodel_without_existence_bridge :
    let f := exampleFrame false
    analysis f ∧ noOpposedPositives f ∧ perfection f f.existence ∧ stability f ∧
    compatible f (perfection f) ∧ ¬existenceBridge f ∧ ¬actual f := by
  obtain ⟨pos, ep, stable⟩ := example_shared_premises false
  have test := example_analysis false
  refine ⟨test, pos, ep, stable, joint_possibility _ test pos _ (fun _ h => h), ?_, ?_⟩
  · intro bridge
    have h := bridge true true (.inr (.inl rfl)) (.inr (.inl rfl))
    simp [exampleFrame, live] at h
  · rintro ⟨x, present, h⟩
    have yes : x = true := h wisdom ⟨(by intro e; cases e), trivial, id⟩
    simp [exampleFrame, live, yes] at present

-- Pairwise controls in the same semantics. The three colors are just
-- indices. The quality indexed by a color excludes the matching candidate.
-- The extra quality indexed by none is existence and holds of all three.
inductive Color where
  | red | green | blue
  deriving DecidableEq

open Color

def triple : Frame Unit Color (Option Color) where
  here := ()
  present := fun _ _ => True
  has := fun q _ x => q ≠ some x
  positive := fun _ => True
  unlimited := fun _ => True
  decomposes := fun _ => False
  opposed := fun _ _ => False
  existence := none

theorem candidate_avoiding_two (a b : Option Color) : ∃ x : Color, a ≠ some x ∧ b ≠ some x := by
  by_cases r : a = some red ∨ b = some red
  · by_cases g : a = some green ∨ b = some green
    · refine ⟨blue, ?_⟩
      rcases r with r | r <;> rcases g with g | g <;> simp_all
    · exact ⟨green, fun h => g (.inl h), fun h => g (.inr h)⟩
  · exact ⟨red, fun h => r (.inl h), fun h => r (.inr h)⟩

theorem pairwise_without_joint_possibility :
    pairwise triple ∧ noOpposedPositives triple ∧ perfection triple triple.existence ∧
    existenceBridge triple ∧ stability triple ∧
    ¬compatible triple (perfection triple) ∧ ¬analysis triple ∧ ¬actual triple := by
  have pos : noOpposedPositives triple := fun _ _ _ _ => id
  have fail : ¬compatible triple (perfection triple) := by
    rintro ⟨_, x, _, h⟩
    exact h (some x) ⟨trivial, trivial, id⟩ rfl
  refine ⟨?_, pos, ⟨trivial, trivial, id⟩, fun _ _ _ _ => trivial,
    fun _ _ _ _ _ _ h => h, fail, ?_, ?_⟩
  · intro a b _ _
    obtain ⟨x, ha, hb⟩ := candidate_avoiding_two a b
    refine ⟨(), x, trivial, ?_⟩
    intro q h
    rcases h with rfl | rfl
    · exact ha
    · exact hb
  · exact fun test => fail (joint_possibility triple test pos _ (fun _ h => h))
  · exact fun ⟨x, h⟩ => fail ⟨(), x, h⟩

end Philosophy.Arguments.DivineExistence.Leibniz
