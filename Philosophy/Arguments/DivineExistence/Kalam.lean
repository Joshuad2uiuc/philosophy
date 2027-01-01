module

public import Std

/-!
# Al-Ghazālī on the beginning of the world

Moderation in Belief, first treatise, first proposition.
Modern reconstruction of the argument from changing states to a cause.
https://bayyinat.org/files/Iqtisad_ghazali_en.pdf#page=45

Integer indices give a strict temporal order. A first occupied index
represents coming to be. Indices before it need not be occupied. The
world aggregates the bodies in this model. Each state represents a single episode
of motion or rest. The extra candidate "source" allows a
cause other than a body or an episode. Causation is primitive and need
not be temporal precedence. The conclusion identifies no particular cause.

The prohibition on an infinite past succession is explicit. This file
does not derive it from traversal, parity or astronomical considerations.
The discrete clock and the reduction from bodies to one world history
are choices of this interpretation.
-/

@[expose] public section
namespace Philosophy.Arguments.DivineExistence.Kalam

inductive Item where
  | world
  | episode (id : Int)
  | source
  deriving DecidableEq

open Item

structure History where
  present : Item → Int → Prop
  causes : Item → Item → Prop

def First (H : History) (x : Item) (t : Int) : Prop :=
  H.present x t ∧ ∀ u, H.present x u → t ≤ u

def Begins (H : History) (x : Item) : Prop := ∃ t, First H x t

def Caused (H : History) (x : Item) : Prop :=
  ∃ y, y ≠ x ∧ H.causes y x

def CausalRule (H : History) : Prop := ∀ x, Begins H x → Caused H x

-- Each occupied moment has an episode, and each occurring episode begins.
-- An episode cannot occur in the absence of the world whose state it is.
structure Observations (H : History) : Prop where
  inhabited : ∃ t, H.present world t
  covered : ∀ t, H.present world t → ∃ i, H.present (episode i) t
  dependent : ∀ i t, H.present (episode i) t → H.present world t
  occurrent : ∀ i t, H.present (episode i) t → Begins H (episode i)

def Onset (H : History) (t : Int) : Prop := ∃ i, First H (episode i) t

def EndlessPast (H : History) : Prop :=
  ∃ f : Nat → Int, (∀ n, Onset H (f n)) ∧ ∀ n, f (n+1) < f n

variable {H : History}

theorem onset_by_present_time (obs : Observations H) {t : Int} (ht : H.present world t) :
    ∃ u, Onset H u ∧ u ≤ t := by
  obtain ⟨i, hi⟩ := obs.covered t ht
  obtain ⟨u, hu⟩ := obs.occurrent i t hi
  exact ⟨u, ⟨i, hu⟩, hu.2 t hi⟩

theorem earlier_onset_of_no_beginning (obs : Observations H) (noFirst : ¬ Begins H world)
    {t : Int} (ht : Onset H t) : ∃ u, Onset H u ∧ u < t := by
  obtain ⟨i, hi⟩ := ht
  have before : ∃ s, H.present world s ∧ s < t := by
    apply Classical.byContradiction
    intro none
    apply noFirst
    refine ⟨t, obs.dependent i t hi.1, ?_⟩
    intro s hs
    exact Int.le_of_not_gt (fun h => none ⟨s, hs, h⟩)
  obtain ⟨s, hs, earlier⟩ := before
  obtain ⟨u, hu, le⟩ := onset_by_present_time obs hs
  exact ⟨u, hu, Int.lt_of_le_of_lt le earlier⟩

-- Choice assembles an actual descending sequence of distinct onset times.
theorem endless_past_of_no_beginning (obs : Observations H) (noFirst : ¬ Begins H world) :
    EndlessPast H := by
  obtain ⟨t, ht⟩ := obs.inhabited
  obtain ⟨u, hu, _⟩ := onset_by_present_time obs ht
  let next (x : {s // Onset H s}) : {s // Onset H s} :=
    ⟨Classical.choose (earlier_onset_of_no_beginning obs noFirst x.property),
     (Classical.choose_spec (earlier_onset_of_no_beginning obs noFirst x.property)).1⟩
  let chain : Nat → {s // Onset H s} := Nat.rec ⟨u, hu⟩ (fun _ x => next x)
  refine ⟨fun n => (chain n).val, fun n => (chain n).property, ?_⟩
  intro n
  exact (Classical.choose_spec (earlier_onset_of_no_beginning obs noFirst (chain n).property)).2

theorem begins_of_no_endless_past (obs : Observations H) (noRegress : ¬ EndlessPast H) :
    Begins H world :=
  Classical.byContradiction fun h => noRegress (endless_past_of_no_beginning obs h)

theorem world_has_cause (obs : Observations H) (noRegress : ¬ EndlessPast H)
    (rule : CausalRule H) : Caused H world :=
  rule world (begins_of_no_endless_past obs noRegress)

-- In this history episode 0 lasts one tick. Episode 1 persists from then on. The source has no
-- first index and is a distinct cause of every item that begins.
def started : History where
  present
    | world, t => 0 ≤ t
    | episode i, t => (i = 0 ∧ t = 0) ∨ (i = 1 ∧ 1 ≤ t)
    | source, _ => True
  causes x y := x = source ∧ y ≠ source

theorem started_observations : Observations started := by
  constructor
  · exact ⟨0, Int.le_refl _⟩
  · intro t ht
    change 0 ≤ t at ht
    by_cases h : t = 0
    · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, by omega⟩⟩
  · intro i t ht
    simp only [started] at ht ⊢
    omega
  · intro i t ht
    simp only [Begins, First, started] at ht ⊢
    refine ⟨i, by omega, ?_⟩
    intro u hu
    omega

theorem started_no_endless_past : ¬ EndlessPast started := by
  rintro ⟨f, onsets, desc⟩
  have bound (n : Nat) : f n = 0 ∨ f n = 1 := by
    obtain ⟨i, hi, least⟩ := onsets n
    simp only [started] at hi least
    have h := least 1
    omega
  have h0 := bound 0
  have h2 := bound 2
  have d0 : f 1 < f 0 := desc 0
  have d1 : f 2 < f 1 := desc 1
  omega

theorem started_causal_rule : CausalRule started := by
  rintro x ⟨t, _, least⟩
  have h : x ≠ source := by
    intro eq
    subst x
    have := least (t-1) trivial
    omega
  exact ⟨source, Ne.symm h, rfl, h⟩

theorem started_model :
    Observations started ∧ ¬ EndlessPast started ∧ CausalRule started ∧
    Begins started world ∧ Caused started world :=
  ⟨started_observations, started_no_endless_past, started_causal_rule,
   begins_of_no_endless_past started_observations started_no_endless_past,
   world_has_cause started_observations started_no_endless_past started_causal_rule⟩

-- A beginningless history. Every tick has its own episode, caused by
-- the previous one. No item causes the world. The causal rule still has
-- infinitely many applications, one to each transient episode.
def unbounded : History where
  present
    | world, _ => True
    | episode i, t => i = t
    | source, _ => False
  causes x y := ∃ i, x = episode (i-1) ∧ y = episode i

theorem unbounded_observations : Observations unbounded := by
  constructor
  · exact ⟨0, trivial⟩
  · exact fun t _ => ⟨t, rfl⟩
  · exact fun _ _ _ => trivial
  · intro i t _
    exact ⟨i, rfl, fun u hu => Int.le_of_eq hu⟩

theorem unbounded_no_beginning : ¬ Begins unbounded world := by
  rintro ⟨t, _, least⟩
  have := least (t-1) trivial
  omega

theorem unbounded_causal_rule : CausalRule unbounded := by
  intro x hx
  cases x with
  | world => exact False.elim (unbounded_no_beginning hx)
  | source =>
    obtain ⟨_, h, _⟩ := hx
    exact False.elim h
  | episode i =>
    exact ⟨episode (i-1), by simp; omega, i, rfl, rfl⟩

theorem unbounded_countermodel :
    Observations unbounded ∧ CausalRule unbounded ∧ EndlessPast unbounded ∧
    ¬ Begins unbounded world ∧ ¬ Caused unbounded world := by
  refine ⟨unbounded_observations, unbounded_causal_rule,
    endless_past_of_no_beginning unbounded_observations unbounded_no_beginning,
    unbounded_no_beginning, ?_⟩
  rintro ⟨_, _, i, _, h⟩
  cases h

end Philosophy.Arguments.DivineExistence.Kalam
