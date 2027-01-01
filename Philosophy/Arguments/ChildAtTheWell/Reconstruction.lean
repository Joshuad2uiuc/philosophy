module

public import Std
import Philosophy.Logic.Paths

/-!
# Mencius — The child at the well

When a passerby sees a child about to fall into a well, does observing alarm alone establish
compassion?
-/

@[expose] public section
namespace Philosophy.Arguments.ChildAtTheWell

namespace Reconstruction

variable {Scene Motive Person : Type}

/-- A person can have several standing motives. Any one of the motives
    elicited in this scene suffices for the immediate affective response. -/
def Alarm (evokes : Scene → Motive → Prop) (has : Motive → Prop) (s : Scene) : Prop :=
  ∃ m, has m ∧ evokes s m

def Sprout (care has : Motive → Prop) : Prop := ∃ m, has m ∧ care m

def Fits (evokes : Scene → Motive → Prop) (yes no : Scene → Prop) (has : Motive → Prop) : Prop :=
  (∀ s, yes s → Alarm evokes has s) ∧ (∀ s, no s → ¬ Alarm evokes has s)

/-- A motive is still available as an explanation if it would have remained
    silent in every observed negative case. Unobserved scenes impose no test. -/
def Available (evokes : Scene → Motive → Prop) (no : Scene → Prop) (m : Motive) : Prop :=
  ∀ s, no s → ¬ evokes s m

def Separating (evokes : Scene → Motive → Prop) (care : Motive → Prop)
    (yes no : Scene → Prop) : Prop :=
  ∃ s, yes s ∧ ∀ m, Available evokes no m → evokes s m → care m

theorem available_of_fit {evokes : Scene → Motive → Prop} {yes no : Scene → Prop}
    {has : Motive → Prop} (h : Fits evokes yes no has) {m : Motive} (owns : has m) :
    Available evokes no m :=
  fun s silent active => h.2 s silent ⟨m, owns, active⟩

/-- Exactly when can an entirely noncompassionate repertoire fit the evidence?
    Different positive observations need not have one common explanation. -/
theorem rival_iff (evokes : Scene → Motive → Prop) (care : Motive → Prop)
    (yes no : Scene → Prop) :
    (∃ has, Fits evokes yes no has ∧ ¬ Sprout care has) ↔
      ∀ s, yes s → ∃ m, Available evokes no m ∧ evokes s m ∧ ¬ care m := by
  constructor
  · rintro ⟨has, fit, rival⟩ s pos
    obtain ⟨m, hm, active⟩ := fit.1 s pos
    exact ⟨m, available_of_fit fit hm, active, fun h => rival ⟨m, hm, h⟩⟩
  · intro cover
    refine ⟨fun m => Available evokes no m ∧ ¬ care m, ⟨?_, ?_⟩, ?_⟩
    · intro s pos
      obtain ⟨m, openM, active, noncare⟩ := cover s pos
      exact ⟨m, ⟨openM, noncare⟩, active⟩
    · rintro s silent ⟨m, owns, active⟩
      exact owns.1 s silent active
    · rintro ⟨m, owns, kind⟩
      exact owns.2 kind

theorem identification (evokes : Scene → Motive → Prop) (care : Motive → Prop)
    (yes no : Scene → Prop) :
    (∀ has, Fits evokes yes no has → Sprout care has) ↔
      Separating evokes care yes no := by
  constructor
  · intro force
    apply Classical.byContradiction
    intro cannot
    have cover : ∀ s, yes s → ∃ m, Available evokes no m ∧ evokes s m ∧ ¬ care m := by
      intro s pos
      apply Classical.byContradiction
      intro none
      apply cannot
      refine ⟨s, pos, ?_⟩
      intro m avail active
      exact Classical.byContradiction fun h => none ⟨m, avail, active, h⟩
    obtain ⟨has, fit, rival⟩ := (rival_iff evokes care yes no).mpr cover
    exact rival (force has fit)
  · rintro ⟨s, pos, only⟩ has fit
    obtain ⟨m, hm, active⟩ := fit.1 s pos
    exact ⟨m, hm, only m (available_of_fit fit hm) active⟩

/-- If every caring cue pattern can also be produced by a noncaring motive
    with exactly the same elicitors, no number of these observations identifies care. -/
theorem hidden_rival (evokes : Scene → Motive → Prop) (care : Motive → Prop)
    (yes no : Scene → Prop) (possible : ∃ has, Fits evokes yes no has)
    (mimic : ∀ m, care m → ∃ u, ¬ care u ∧ ∀ s, evokes s m ↔ evokes s u) :
    ∃ has, Fits evokes yes no has ∧ ¬ Sprout care has := by
  apply (rival_iff _ _ _ _).mpr
  obtain ⟨has, fit⟩ := possible
  intro s pos
  obtain ⟨m, owns, active⟩ := fit.1 s pos
  have ok := available_of_fit fit owns
  by_cases c : care m
  · obtain ⟨u, other, same⟩ := mimic m c
    exact ⟨u, fun t h activeU => ok t h ((same t).mpr activeU), (same s).mp active, other⟩
  · exact ⟨m, ok, active, c⟩

/-- On a richer reading the response is described as commiseration already.
    To generalize to everyone, a corresponding premise is needed for each person. -/
theorem universal (evokes : Scene → Motive → Prop) (care : Motive → Prop)
    (has : Person → Motive → Prop) (well : Scene)
    (each : ∀ p, ∃ m, has p m ∧ evokes well m ∧ care m) :
    ∀ p, Sprout care (has p) := by
  intro p
  obtain ⟨m, hm, _, c⟩ := each p
  exact ⟨m, hm, c⟩

inductive Ground | compassion | parents | praise | disrepute | startle
  deriving DecidableEq

inductive Case | well | suddenNoise | distant
  deriving DecidableEq

open Ground Case

def evokesAt : Case → Ground → Prop
  | well, compassion | well, startle | suddenNoise, startle => True
  | _, _ => False

def cares (m : Ground) := m = compassion
def first (s : Case) := s = well
def noneSeen (_ : Case) := False
def noise (s : Case) := s = suddenNoise
def kind (m : Ground) := m = compassion
def startled (m : Ground) := m = startle

theorem three_exclusions :
    ¬ evokesAt well parents ∧ ¬ evokesAt well praise ∧ ¬ evokesAt well disrepute :=
  ⟨id, id, id⟩

theorem compassionate_fit : Fits evokesAt first noise kind := by
  constructor
  · rintro _ rfl
    exact ⟨compassion, rfl, trivial⟩
  · rintro _ rfl ⟨m, rfl, active⟩
    exact active

theorem surprise_rival :
    Fits evokesAt first noneSeen kind ∧ Sprout cares kind ∧
    Fits evokesAt first noneSeen startled ∧ ¬ Sprout cares startled := by
  refine ⟨⟨compassionate_fit.1, fun _ h => h.elim⟩, ⟨compassion, rfl, rfl⟩,
    ⟨?_, fun _ h => h.elim⟩, ?_⟩
  · rintro _ rfl
    exact ⟨startle, rfl, trivial⟩
  · rintro ⟨m, hm, hc⟩
    exact (show Ground.startle ≠ compassion by decide) (hm.symm.trans hc)

theorem control_identifies :
    ∀ has, Fits evokesAt first noise has → Sprout cares has := by
  apply (identification _ _ _ _).mpr
  refine ⟨well, rfl, ?_⟩
  intro m avail active
  cases m with
  | compassion => rfl
  | startle => exact (avail suddenNoise rfl trivial).elim
  | parents | praise | disrepute => exact active.elim

theorem sample_limit :
    ∃ has : Bool → Ground → Prop,
      Fits evokesAt first noise (has true) ∧ ¬ (∀ p, Sprout cares (has p)) := by
  refine ⟨fun p => if p then kind else startled, compassionate_fit, ?_⟩
  intro h
  exact surprise_rival.2.2.2 (h false)

/-- A separate interpretation of cultivation. A licensed extension step
    is a further commitment, never inferred from the initial alarm alone. -/
inductive Reached (step : Scene → Scene → Prop) (s : Scene) : Scene → Prop
  | seed : Reached step s s
  | extend {x y} : Reached step s x → step x y → Reached step s y

def Develops (step : Scene → Scene → Prop) (concern : Scene → Prop) : Prop :=
  ∀ x y, concern x → step x y → concern y

theorem cultivation (step : Scene → Scene → Prop) (s t : Scene) :
    (∀ concern, Develops step concern → concern s → concern t) ↔ Reached step s t := by
  constructor
  · intro h
    exact h (Reached step s) (fun _ _ fromX edge => .extend fromX edge) .seed
  · intro path concern close start
    exact Logic.Paths.forward (p := concern) ((Logic.Paths.directed Reached.rec).mp path)
      (fun a b edge h => close a b h edge) start

theorem root_without_extension :
    Sprout cares kind ∧ Alarm evokesAt kind well ∧ ¬ Alarm evokesAt kind distant := by
  refine ⟨⟨compassion, rfl, rfl⟩, compassionate_fit.1 _ rfl, ?_⟩
  rintro ⟨m, rfl, active⟩
  exact active

end Reconstruction

end Philosophy.Arguments.ChildAtTheWell
end
