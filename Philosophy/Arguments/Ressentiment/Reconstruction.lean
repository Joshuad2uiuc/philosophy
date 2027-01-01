module

public import Std

/-!
# Nietzsche — Ressentiment and the slave revolt in morality

What does an origin in ressentiment establish about the worth of teaching restraint today?
-/

@[expose] public section
namespace Philosophy.Arguments.Ressentiment

/-!
Genealogy of Morals, Preface 6, I 10–14, II 12.
The origin of a judgment, evidence of a free choice, and a present
assessment of the practice are three different questions.
-/
namespace Reconstruction
variable {E T P : Type}

/-- An episode from which a reactive evaluation might arise. The
profile is the image of the enemy, which may be distorted. -/
structure History (E T : Type) where
  injured : E → Prop
  couldAnswer : E → Prop
  nursed : E → Prop
  image : E → T → Prop
  contrary : T → T
  reverse : ∀ t, contrary (contrary t) = t
  distinct : ∀ t, contrary t ≠ t

def grievance (g : History E T) (e : E) :=
  g.injured e ∧ ¬ g.couldAnswer e ∧ g.nursed e

def condemns (g : History E T) (t : T) := ∃ e, grievance g e ∧ g.image e t
def praises (g : History E T) (t : T) := condemns g (g.contrary t)

/-- The rival starts from a self-affirmation; reactive evaluation
starts from the enemy. Full inversion is a further hypothesis. -/
def reversal (g : History E T) (noble : T → Prop) :=
  (∀ t, condemns g t ↔ noble t) ∧ (∀ t, praises g t ↔ ¬ noble t)

def divides (opposite : T → T) (profile : T → Prop) :=
  ∀ t, profile (opposite t) ↔ ¬ profile t

/-- A history produces the exact reverse partition only if it targets
exactly the earlier goods and those goods already separate opposites. -/
theorem reversal_iff (g : History E T) (noble : T → Prop) :
    reversal g noble ↔
    ((∀ e t, grievance g e → g.image e t → noble t) ∧
     (∀ t, noble t → ∃ e, grievance g e ∧ g.image e t)) ∧ divides g.contrary noble := by
  constructor
  · rintro ⟨blame, praise⟩
    refine ⟨⟨fun e t he ht => (blame t).mp ⟨e, he, ht⟩,
      fun t => (blame t).mpr⟩, ?_⟩
    intro t
    exact (blame (g.contrary t)).symm.trans (praise t)
  · rintro ⟨⟨only, every⟩, split⟩
    have eq (t) : condemns g t ↔ noble t := by
      constructor
      · rintro ⟨e, he, ht⟩
        exact only e t he ht
      · exact every t
    exact ⟨eq, fun t => (eq (g.contrary t)).trans (split t)⟩

/-- A narrower conclusion when enemies are only imperfect images. -/
theorem local_inversion (g : History E T) (t : T) (hit : condemns g t)
    (free : ¬ condemns g (g.contrary t)) :
    praises g (g.contrary t) ∧ ¬ praises g t ∧ ¬ condemns g (g.contrary t) := by
  unfold praises
  rw [g.reverse]
  exact ⟨hit, free, free⟩

/-- Suppress the persistence of a grievance in one episode only. -/
def release (g : History E T) (e : E) : History E T :=
  { g with nursed := fun f => g.nursed f ∧ f ≠ e }

def root (g : History E T) (t : T) (e : E) :=
  grievance g e ∧ g.image e (g.contrary t)

/-- A contributing episode can fail to be individually indispensable
when two independent grievances give rise to the same praise. -/
theorem pivotal_iff (g : History E T) (t : T) (e : E) :
    (praises g t ∧ ¬ praises (release g e) t) ↔
    root g t e ∧ ∀ f, root g t f → f = e := by
  constructor
  · rintro ⟨⟨a, ga, ia⟩, no⟩
    have unique (f) (h : root g t f) : f = e := by
      apply Classical.byContradiction
      intro ne
      exact no ⟨f, ⟨h.1.1, h.1.2.1, h.1.2.2, ne⟩, h.2⟩
    have eq := unique a ⟨ga, ia⟩
    exact ⟨eq ▸ (show root g t a from ⟨ga, ia⟩), unique⟩
  · rintro ⟨he, only⟩
    refine ⟨⟨e, he⟩, ?_⟩
    rintro ⟨f, ⟨hurt, denied, held, ne⟩, image⟩
    exact ne (only f ⟨⟨hurt, denied, held⟩, image⟩)

theorem multiple_roots (g : History E T) (t : T) (x y : E)
    (hx : root g t x) (hy : root g t y) (diff : x ≠ y) :
    ∀ e, praises (release g e) t := by
  intro e
  apply Classical.byContradiction
  intro no
  have only := ((pivotal_iff g t e).mp ⟨⟨x, hx⟩, no⟩).2
  exact diff ((only x hx).trans (only y hy).symm)

/-- The original episodes are offered as evidence of voluntary restraint.
A deliberate choice would require that the alternative was available. -/
def exemplary (g : History E T) (t : T) (voluntary : E → Prop) :=
  ∃ e, grievance g e ∧ g.image e (g.contrary t) ∧ voluntary e

theorem origin_undercuts (g : History E T) (t : T) (voluntary : E → Prop)
    (could : ∀ e, voluntary e → g.couldAnswer e) (praised : praises g t) :
    (∃ e, grievance g e ∧ g.image e (g.contrary t) ∧ ¬ voluntary e) ∧
      ¬ exemplary g t voluntary := by
  obtain ⟨e, he, image⟩ := praised
  refine ⟨⟨e, he, image, fun v => he.2.1 (could _ v)⟩, ?_⟩
  rintro ⟨f, hf, _, vol⟩
  exact hf.2.1 (could _ vol)

/-- A community receiving a rule that praises restraint. These may
be different people and circumstances from the original episodes. -/
structure Audience (P : Type) where
  able : P → Prop
  inclined : P → Prop
  accepts : P → Prop

def strikes (a : Audience P) (teach : Prop) (i : P) :=
  a.able i ∧ a.inclined i ∧ ¬ (teach ∧ a.accepts i)

def responsive (a : Audience P) (i : P) := a.able i ∧ a.inclined i ∧ a.accepts i

/-- What difference does transmitting this particular valuation make? -/
theorem effect_iff (a : Audience P) (teach : Prop) (i : P) :
    (strikes a False i ∧ ¬ strikes a teach i) ↔ teach ∧ responsive a i := by
  unfold strikes responsive
  grind

theorem no_new_strike (a : Audience P) (teach : Prop) (i : P) :
    strikes a teach i → strikes a False i :=
  fun h => ⟨h.1, h.2.1, fun e => e.1⟩

/-- The same publicly described criterion in different present
conditions. Respond by force exactly where protection requires it. -/
def apt (a : Audience P) (required : P → Prop) (teach : Prop) (i : P) :=
  strikes a teach i ↔ required i

def improves (before after : P → Prop) :=
  (∀ i, before i → after i) ∧ ∃ i, after i ∧ ¬ before i

def helps (a : Audience P) (required : P → Prop) (teach : Prop) :=
  improves (apt a required False) (apt a required teach)

def hurts (a : Audience P) (required : P → Prop) (teach : Prop) :=
  improves (apt a required teach) (apt a required False)

/-- Two local contrasts isolate the disputed bridge to criticism. -/
theorem gain_iff (a : Audience P) (required : P → Prop) (teach : Prop) (i : P) :
    (apt a required teach i ∧ ¬ apt a required False i) ↔
      teach ∧ responsive a i ∧ ¬ required i := by
  have eff := effect_iff a teach i
  have mono := no_new_strike a teach i
  unfold apt
  grind

theorem loss_iff (a : Audience P) (required : P → Prop) (teach : Prop) (i : P) :
    (apt a required False i ∧ ¬ apt a required teach i) ↔
      teach ∧ responsive a i ∧ required i := by
  have eff := effect_iff a teach i
  have mono := no_new_strike a teach i
  unfold apt
  grind

theorem helps_iff (a : Audience P) (required : P → Prop) (teach : Prop) :
    helps a required teach ↔
      teach ∧ (∃ i, responsive a i) ∧ ∀ i, responsive a i → ¬ required i := by
  constructor
  · rintro ⟨all, i, gain⟩
    obtain ⟨on, hi, _⟩ := (gain_iff _ _ _ _).mp gain
    refine ⟨on, ⟨i, hi⟩, ?_⟩
    intro j hj need
    have bad := (loss_iff a required teach j).mpr ⟨on, hj, need⟩
    exact bad.2 (all j bad.1)
  · rintro ⟨on, ⟨i, hi⟩, ok⟩
    refine ⟨?_, i, (gain_iff _ _ _ _).mpr ⟨on, hi, ok i hi⟩⟩
    intro j before
    apply Classical.byContradiction
    intro no
    obtain ⟨_, hj, req⟩ := (loss_iff a required teach j).mp ⟨before, no⟩
    exact ok j hj req

theorem hurts_iff (a : Audience P) (required : P → Prop) (teach : Prop) :
    hurts a required teach ↔
      teach ∧ (∃ i, responsive a i) ∧ ∀ i, responsive a i → required i := by
  constructor
  · rintro ⟨all, i, loss⟩
    obtain ⟨on, hi, _⟩ := (loss_iff _ _ _ _).mp loss
    refine ⟨on, ⟨i, hi⟩, ?_⟩
    intro j hj
    apply Classical.byContradiction
    intro safe
    have good := (gain_iff a required teach j).mpr ⟨on, hj, safe⟩
    exact good.2 (all j good.1)
  · rintro ⟨on, ⟨i, hi⟩, need⟩
    refine ⟨?_, i, (loss_iff _ _ _ _).mpr ⟨on, hi, need i hi⟩⟩
    intro j after
    apply Classical.byContradiction
    intro no
    obtain ⟨_, hj, safe⟩ := (gain_iff a required teach j).mp ⟨after, no⟩
    exact safe (need j hj)

/-- Hold the whole origin and the present audience fixed. Vary only
whether retaliation would serve the independently stated end. -/
theorem same_history (g : History E T) (t : T) (a : Audience P) :
    ((∃ need, helps a need (praises g t)) ∧ (∃ need, hurts a need (praises g t))) ↔
      praises g t ∧ ∃ i, responsive a i := by
  constructor
  · rintro ⟨⟨need, good⟩, _⟩
    have h := (helps_iff _ _ _).mp good
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨praise, moves⟩
    exact ⟨⟨fun _ => False, (helps_iff _ _ _).mpr ⟨praise, moves, fun _ _ => id⟩⟩,
      ⟨fun _ => True, (hurts_iff _ _ _).mpr ⟨praise, moves, fun _ _ => trivial⟩⟩⟩

/-- A uniform suspicion of every practice with this source would miss
the beneficial cases. In a mixed audience the criterion can stay silent. -/
theorem mixed (a : Audience P) (required : P → Prop) (teach : Prop)
    (i j : P) (hi : responsive a i) (hj : responsive a j)
    (yes : required i) (no : ¬ required j) :
    ¬ helps a required teach ∧ ¬ hurts a required teach :=
  ⟨fun h => ((helps_iff _ _ _).mp h).2.2 i hi yes,
    fun h => no (((hurts_iff _ _ _).mp h).2.2 j hj)⟩

/-! One aspect of the bird/lamb comparison, using a single trait pair. -/
inductive Trait where
  | force | restraint
  deriving DecidableEq
open Trait

def contrary : Trait → Trait
  | force => restraint
  | restraint => force

def lamb (enemy : Trait → Prop) : History Unit Trait where
  injured := fun _ => True
  couldAnswer := fun _ => False
  nursed := fun _ => True
  image := fun _ => enemy
  contrary := contrary
  reverse := by intro t; cases t <;> rfl
  distinct := by intro t; cases t <;> decide

def admired (t : Trait) := t = force
def receivers : Audience Bool := ⟨fun _ => True, fun _ => True, fun _ => True⟩

theorem lambs :
    reversal (lamb admired) admired ∧ praises (lamb admired) restraint ∧
    helps receivers (fun _ => False) (praises (lamb admired) restraint) ∧
    hurts receivers (fun _ => True) (praises (lamb admired) restraint) ∧
    ¬ helps receivers (fun i => i = true) (praises (lamb admired) restraint) ∧
    ¬ hurts receivers (fun i => i = true) (praises (lamb admired) restraint) := by
  have claim : praises (lamb admired) restraint :=
    ⟨(), ⟨trivial, id, trivial⟩, rfl⟩
  have all (i) : responsive receivers i := ⟨trivial, trivial, trivial⟩
  refine ⟨(reversal_iff _ _).mpr ?_, claim, (helps_iff _ _ _).mpr
    ⟨claim, ⟨true, all true⟩, fun _ _ => id⟩, (hurts_iff _ _ _).mpr
    ⟨claim, ⟨true, all true⟩, fun _ _ => trivial⟩,
    mixed _ _ _ true false (all _) (all _) rfl (by decide)⟩
  refine ⟨⟨fun _ _ _ h => h, fun _ h => ⟨(), ⟨trivial, id, trivial⟩, h⟩⟩, ?_⟩
  intro t
  cases t <;> simp [lamb, contrary, admired]

theorem distorted :
    praises (lamb (fun _ => True)) restraint ∧
    condemns (lamb (fun _ => True)) restraint ∧
    ¬ reversal (lamb (fun _ => True)) admired := by
  have h (t) : condemns (lamb (fun _ => True)) t := ⟨(), ⟨trivial, id, trivial⟩, trivial⟩
  exact ⟨h force, h restraint, fun r => by cases (r.1 restraint).mp (h _)⟩

end Reconstruction

end Philosophy.Arguments.Ressentiment
end
