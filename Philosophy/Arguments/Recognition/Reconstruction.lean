module

public import Std

/-!
# Hegel — Lordship and bondage

Does the lord need approval from someone he accepts as an independent judge, or can obedience
serve his purpose?
-/

@[expose] public section
namespace Philosophy.Arguments.Recognition

namespace Reconstruction

/-- 'regards a b' records a's practical acknowledgment of b's independent
    standing. 'forced a b' means that a would comply with b even after
    withdrawing that acknowledgment. Both can hold at once. -/
structure Encounter (A : Type) where
  alive : A → Prop
  regards : A → A → Prop
  forced : A → A → Prop

abbrev Verdict (A : Type) := (A → Prop) → Prop

variable {A : Type}

def openTo (s : Encounter A) (judge claimant : A) : Prop :=
  judge ≠ claimant ∧ s.alive judge ∧ s.alive claimant

/-- Withdrawing voluntary assent leaves each constraint in place. -/
def response (s : Encounter A) (b : A) (withdraw : A → Prop) (a : A) : Prop :=
  openTo s a b ∧ (s.forced a b ∨ (s.regards a b ∧ ¬ withdraw a))

def actual (s : Encounter A) (b : A) := response s b (fun _ => False)

def mutualStanding (s : Encounter A) (a b : A) : Prop :=
  openTo s a b ∧ s.regards a b ∧ s.regards b a

/-- Test the claimant's standard for the force of others' answers on
    arbitrary answer profiles. No reciprocity claim occurs in this test. -/
def respects (s : Encounter A) (b : A) (P : Verdict A) : Prop :=
  ∀ u v, (∀ i, s.regards b i → (u i ↔ v i)) → (P u ↔ P v)

def matters (s : Encounter A) (b : A) (P : Verdict A) (group : A → Prop) : Prop :=
  P (actual s b) ∧ ¬ P (response s b group)

theorem screen (s : Encounter A) (b : A) (P : Verdict A) :
    respects s b P ↔ ∀ u, P u ↔ P (fun i => u i ∧ s.regards b i) := by
  constructor
  · intro ok u
    exact ok _ _ (fun _ reg => ⟨fun yes => ⟨yes, reg⟩, And.left⟩)
  · intro prune u v same
    have eq : (fun i => u i ∧ s.regards b i) = (fun i => v i ∧ s.regards b i) := by
      funext i
      exact propext ⟨fun h => ⟨(same _ h.2).mp h.1, h.2⟩,
        fun h => ⟨(same _ h.2).mpr h.1, h.2⟩⟩
    exact (prune u).trans ((congrArg P eq) ▸ (prune v).symm)

theorem response_lost (s : Encounter A) (a b : A) (group : A → Prop) :
    (actual s b a ∧ ¬ response s b group a) ↔
      openTo s a b ∧ s.regards a b ∧ group a ∧ ¬ s.forced a b := by
  constructor
  · rintro ⟨⟨live, imposed | ⟨yes, _⟩⟩, no⟩
    · exact False.elim (no ⟨live, .inl imposed⟩)
    · exact ⟨live, yes, Classical.byContradiction
        (fun absent => no ⟨live, .inr ⟨yes, absent⟩⟩), fun forced => no ⟨live, .inl forced⟩⟩
  · rintro ⟨live, yes, inside, free⟩
    refine ⟨⟨live, .inr ⟨yes, id⟩⟩, ?_⟩
    rintro ⟨_, forced | ⟨_, absent⟩⟩
    · exact free forced
    · exact absent inside

theorem compelled_unchanged (s : Encounter A) (b : A) {group : A → Prop}
    (constraint : ∀ a, group a → s.forced a b) :
    actual s b = response s b group := by
  funext a
  apply propext
  constructor
  · intro yes
    exact Classical.byContradiction fun no =>
      let w := (response_lost s a b group).mp ⟨yes, no⟩
      w.2.2.2 (constraint a w.2.2.1)
  · rintro ⟨live, forced | ⟨yes, _⟩⟩
    · exact ⟨live, .inl forced⟩
    · exact ⟨live, .inr ⟨yes, id⟩⟩

theorem pressure_blocks (s : Encounter A) (b : A) (P : Verdict A) (group : A → Prop)
    (constraint : ∀ a, group a → s.forced a b) : ¬ matters s b P group := by
  rintro ⟨yes, no⟩
  exact no ((congrArg P (compelled_unchanged s b constraint)).mp yes)

/-- Even collective dependence requires some reciprocal relation.
    There is no assumption of a finite society or a monotone verdict. -/
theorem reciprocity {s : Encounter A} {b : A} {P : Verdict A} {group : A → Prop}
    (ok : respects s b P) (depends : matters s b P group) :
    ∃ a, group a ∧ mutualStanding s a b ∧ ¬ s.forced a b := by
  apply Classical.byContradiction
  intro none
  apply depends.2
  apply (ok _ _ ?_).mp depends.1
  intro i admitted
  constructor
  · intro actualYes
    apply Classical.byContradiction
    intro absent
    obtain ⟨live, yes, inside, free⟩ := (response_lost s i b group).mp ⟨actualYes, absent⟩
    exact none ⟨i, inside, ⟨live, yes, admitted⟩, free⟩
  · rintro ⟨live, forced | ⟨yes, _⟩⟩
    · exact ⟨live, .inl forced⟩
    · exact ⟨live, .inr ⟨yes, id⟩⟩

def consult (i : A) : Verdict A := fun profile => profile i

theorem possible_confirmation (s : Encounter A) (b : A) (group : A → Prop) :
    (∃ P, respects s b P ∧ matters s b P group) ↔
    ∃ a, group a ∧ mutualStanding s a b ∧ ¬ s.forced a b := by
  constructor
  · rintro ⟨P, ok, yes⟩
    exact reciprocity ok yes
  · rintro ⟨a, member, ⟨live, yes, admitted⟩, free⟩
    exact ⟨consult a, fun _ _ eq => eq a admitted,
      (response_lost s a b group).mpr ⟨live, yes, member, free⟩⟩

theorem defeated_by_death {s : Encounter A} {a b : A} (dead : ¬ s.alive a) :
    ¬ actual s b a ∧ ∀ P, ¬ matters s b P (fun i => i = a) := by
  refine ⟨fun h => dead h.1.2.1, ?_⟩
  intro P
  have eq : actual s b = response s b (fun i => i = a) := by
    funext i
    by_cases same : i = a
    · subst i
      exact propext ⟨fun h => False.elim (dead h.1.2.1), fun h => False.elim (dead h.1.2.1)⟩
    · simp [actual, response, same]
  exact fun h => h.2 ((congrArg P eq).mp h.1)

/- A lord, a worker and an additional witness. Each dimension can vary. -/
inductive Person where
  | lord | worker | witness
  deriving DecidableEq
open Person

def scene (force sincere admits : Prop) : Encounter Person where
  alive := fun _ => True
  regards := fun a b =>
    (a = worker ∧ b = lord ∧ sincere) ∨ (a = lord ∧ b = worker ∧ admits)
  forced := fun a b => a = worker ∧ b = lord ∧ force

def alone (a : Person) : Person → Prop := fun i => i = a

/-- Withdrawal of the worker's personal endorsement leaves success on
    a test of command intact, even with one-sided standing. -/
theorem lordship :
    let s := scene True True False
    s.regards worker lord ∧ ¬ s.regards lord worker ∧
    actual s lord worker ∧ response s lord (alone worker) worker ∧
    (∀ P, ¬ matters s lord P (alone worker)) ∧
    ¬ ∃ P group, respects s lord P ∧ matters s lord P group := by
  refine ⟨by simp [scene], by simp [scene],
    by simp [actual, response, openTo, scene], by simp [response, openTo, scene],
    fun P => pressure_blocks _ _ P _ (by simp [alone, scene]), ?_⟩
  rintro ⟨P, group, ok, depends⟩
  obtain ⟨a, _, h, _⟩ := reciprocity ok depends
  simp [mutualStanding, scene] at h

theorem forced_agreement :
    let sincere := scene True True True
    let dissent := scene True False True
    actual sincere lord worker ∧ actual sincere lord = actual dissent lord ∧
    mutualStanding sincere worker lord ∧ ¬ mutualStanding dissent worker lord ∧
    (∀ P, ¬ matters sincere lord P (alone worker)) := by
  refine ⟨by simp [actual, response, openTo, scene], ?_, by simp [mutualStanding, openTo, scene],
          by simp [mutualStanding, scene], ?_⟩
  · funext i
    cases i <;> simp [actual, response, openTo, scene]
  · exact fun P => pressure_blocks _ _ P _ (by simp [alone, scene])

theorem one_sided :
    let s := scene False True False
    matters s lord (consult worker) (alone worker) ∧ ¬ mutualStanding s worker lord ∧
    ¬ respects s lord (consult worker) := by
  have dep : matters (scene False True False) lord (consult worker) (alone worker) :=
    (response_lost _ _ _ _).mpr (by simp [openTo, scene, alone])
  refine ⟨dep, by simp [mutualStanding, scene], ?_⟩
  intro ok
  obtain ⟨a, eq, pair, _⟩ := reciprocity ok dep
  change a = worker at eq
  subst a
  simp [mutualStanding, scene] at pair

theorem two_way :
    let s := scene False True True
    respects s lord (consult worker) ∧ matters s lord (consult worker) (alone worker) ∧
    respects s worker (consult lord) ∧ matters s worker (consult lord) (alone lord) := by
  refine ⟨fun _ _ agree => agree worker (by simp [scene]), ?_,
    fun _ _ agree => agree lord (by simp [scene]), ?_⟩ <;>
    exact (response_lost _ _ _ _).mpr (by simp [openTo, scene, alone])

def council : Encounter Person where
  alive := fun _ => True
  regards := fun a b => a ≠ b
  forced := fun _ _ => False

def eitherPeer : Verdict Person := fun profile => profile worker ∨ profile witness

theorem joint_only :
    respects council lord eitherPeer ∧
    matters council lord eitherPeer (fun a => a ≠ lord) ∧
    (∀ a, ¬ matters council lord eitherPeer (alone a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v agree
    exact or_congr (agree worker (by simp [council])) (agree witness (by simp [council]))
  · simp [matters, eitherPeer, actual, response, openTo, council]
  · intro a
    cases a <;> simp [matters, eitherPeer, actual, response, openTo, council, alone]

/-! What can each participant tell from this encounter? Every encounter
    giving the same observations is admitted as a possible alternative.
    The policy for observing pressure stays fixed across alternatives. -/

/-- Each person knows their own acknowledgments and constraints and sees
    all public answers. With 'visible', everyone sees all constraints. -/
def sameView (visible : Prop) (i : A) (s t : Encounter A) : Prop :=
  (∀ j, s.regards i j ↔ t.regards i j) ∧
  (∀ j k, actual s k j ↔ actual t k j) ∧
  (∀ j k, j = i ∨ visible → (s.forced j k ↔ t.forced j k))

def knows (visible : Prop) (i : A) (s : Encounter A) (P : Encounter A → Prop) : Prop :=
  ∀ t, sameView visible i s t → P t

theorem factive {visible : Prop} {i : A} {s : Encounter A} {P : Encounter A → Prop}
    (h : knows visible i s P) : P s :=
  h s ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem standing_swap {s : Encounter A} {a b : A} (h : mutualStanding s a b) :
    mutualStanding s b a :=
  ⟨⟨Ne.symm h.1.1, h.1.2.2, h.1.2.1⟩, h.2.2, h.2.1⟩

/-- Replace b's acknowledgment of a by a constraint on that answer.
    An existing constraint suffices to hide the change even in public. -/
def substitutePressure (s : Encounter A) (a b : A) : Encounter A :=
  { s with
    regards := fun i j => s.regards i j ∧ ¬ (i = b ∧ j = a)
    forced := fun i j => s.forced i j ∨ (i = b ∧ j = a ∧ s.regards i j) }

theorem indistinguishable {visible : Prop} (s : Encounter A) {a b : A}
    (distinct : a ≠ b) (cover : visible → s.forced b a) :
    sameView visible a s (substitutePressure s a b) := by
  refine ⟨fun j => by simp [substitutePressure, distinct], ?_, ?_⟩
  · intro i j
    by_cases ib : i = b <;> by_cases ja : j = a <;>
      simp [actual, response, openTo, substitutePressure, ib, ja]
  · intro i j observed
    refine ⟨Or.inl, ?_⟩
    rintro (prior | ⟨ib, ja, _⟩)
    · exact prior
    · subst i
      subst j
      exact cover (observed.resolve_left (Ne.symm distinct))

theorem answer_of_standing {s : Encounter A} {a b : A} (h : mutualStanding s a b) :
    actual s b a :=
  ⟨h.1, .inr ⟨h.2.1, id⟩⟩

/-- A can tell that the encounter is reciprocal just when it is, the
    pressure conditions are visible, and B's answer is unforced.
    A need not rely on an inference from A's own public answer. -/
theorem awareness_iff (visible : Prop) (s : Encounter A) (a b : A) :
    knows visible a s (fun t => mutualStanding t a b) ↔
    mutualStanding s a b ∧ visible ∧ ¬ s.forced b a := by
  constructor
  · intro h
    have here := factive h
    have impossible : ¬ (visible → s.forced b a) := by
      intro cover
      have there := h _ (indistinguishable s here.1.1 cover)
      exact there.2.2.2 ⟨rfl, rfl⟩
    exact ⟨here, Classical.byContradiction (fun no => impossible (fun v => (no v).elim)),
      fun forced => impossible (fun _ => forced)⟩
  · rintro ⟨standing, shown, free⟩ t view
    have answer := (view.2.1 b a).mp (answer_of_standing (standing_swap standing))
    have voluntary := answer.2.resolve_left
      (fun force => free ((view.2.2 b a (.inr shown)).mpr force))
    exact standing_swap ⟨answer.1, voluntary.1, (view.1 b).mp standing.2.1⟩

/-- For one observer, the operational counterpart is possible dependence
    on this particular peer under some standard that respects standing. -/
theorem awareness_confirmation (visible : Prop) (s : Encounter A) (a b : A) :
    knows visible a s (fun t => mutualStanding t a b) ↔
    visible ∧ ∃ P, respects s a P ∧ matters s a P (fun i => i = b) := by
  rw [awareness_iff, possible_confirmation]
  constructor
  · rintro ⟨pair, shown, free⟩
    exact ⟨shown, b, rfl, standing_swap pair, free⟩
  · rintro ⟨shown, i, rfl, pair, free⟩
    exact ⟨standing_swap pair, shown, free⟩

/-- Level zero is mutual acknowledgment. At each further level both
    parties can tell that the preceding level holds. -/
def recognition (visible : Prop) (a b : A) : Nat → Encounter A → Prop
  | 0, s => mutualStanding s a b
  | n+1, s => knows visible a s (recognition visible a b n) ∧
              knows visible b s (recognition visible a b n)

theorem reflective_iff (visible : Prop) (s : Encounter A) (a b : A) :
    recognition visible a b 1 s ↔
    mutualStanding s a b ∧ visible ∧ ¬ s.forced a b ∧ ¬ s.forced b a := by
  have swap : knows visible b s (fun t => mutualStanding t a b) ↔
      knows visible b s (fun t => mutualStanding t b a) :=
    ⟨fun h t v => standing_swap (h t v), fun h t v => standing_swap (h t v)⟩
  change (knows visible a s (fun t => mutualStanding t a b) ∧
    knows visible b s (fun t => mutualStanding t a b)) ↔ _
  rw [swap, awareness_iff, awareness_iff]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2.2.2, h.1.2.2⟩,
    fun h => ⟨⟨h.1, h.2.1, h.2.2.2⟩, ⟨standing_swap h.1, h.2.1, h.2.2.1⟩⟩⟩

/-- At level one the public record alone suffices. Any observer with
    that record can therefore verify level one. -/
theorem public_evidence {visible : Prop} {s : Encounter A} {a b : A}
    (h : recognition visible a b 1 s) (i : A) :
    knows visible i s (recognition visible a b 1) := by
  obtain ⟨pair, shown, ab, ba⟩ := (reflective_iff visible s a b).mp h
  intro t view
  have freeAB : ¬ t.forced a b := fun f => ab ((view.2.2 a b (.inr shown)).mpr f)
  have freeBA : ¬ t.forced b a := fun f => ba ((view.2.2 b a (.inr shown)).mpr f)
  have left := (view.2.1 a b).mp (answer_of_standing pair)
  have right := (view.2.1 b a).mp (answer_of_standing (standing_swap pair))
  exact (reflective_iff visible t a b).mpr
    ⟨⟨left.1, (left.2.resolve_left freeAB).1, (right.2.resolve_left freeBA).1⟩,
      shown, freeAB, freeBA⟩

theorem every_depth (visible : Prop) (a b : A) (n : Nat) (s : Encounter A) :
    recognition visible a b (n+1) s ↔ recognition visible a b 1 s := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [recognition]
    exact ⟨fun h => (ih s).mp (factive h.1),
      fun h => ⟨fun t v => (ih t).mpr (public_evidence h a t v),
                fun t v => (ih t).mpr (public_evidence h b t v)⟩⟩

theorem pressure_hidden (s : Encounter A) (a b : A) :
    ¬ knows False a s (fun t => mutualStanding t a b) :=
  fun h => ((awareness_iff False s a b).mp h).2.1

theorem worker_and_lord :
    let free := scene False True True
    let pressed := scene True True True
    (∀ n, recognition True worker lord (n+1) free) ∧
    ¬ recognition False worker lord 1 free ∧
    knows True worker pressed (fun t => mutualStanding t worker lord) ∧
    ¬ knows True lord pressed (fun t => mutualStanding t lord worker) := by
  refine ⟨fun n => (every_depth _ _ _ n _).mpr ?_, ?_, ?_, ?_⟩ <;>
    simp only [reflective_iff, awareness_iff] <;>
    simp [mutualStanding, openTo, scene]

end Reconstruction

end Philosophy.Arguments.Recognition
end
