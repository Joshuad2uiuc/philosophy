module

public import Philosophy.Critiques.Bulgakov.Judgment

/-!
# Can formal opposition supply a determinate world?

Bulgakov, *The Tragedy of Philosophy*, I.2.A and Excursus III.2.2,
Russian edition (Nauka, 1993), pp. 350–353, 510–514. On p. 514 he asks
what becomes of the insect or the blade of grass. On pp. 503–506 he
himself records Fichte's requirement of a check for empirical life.

Compare Fichte, *Grundlage der gesammten Wissenschaftslehre* (1794/95),
§2 item 4 and the opening of §3. The form of opposing is independent.
Given the act, the I determines the formal opposite. Section 5 requires
an impetus for actual life and denies that it inserts alien contents.

Our initial cases are partial specifications of an argument, including
one where only the first principle has been invoked. They are not stages
in the history of an actual mind. The two signs merely name places in a
contrast. Compare [Fichte, Part III, §§7 and 10, item 21](https://johann-gottlieb-fichte.org/works/grundlage-der-gesammten-wissenschaftslehre/dritter-theil)
and [Bulgakov, Excursus III.2.2](https://predanie.ru/book/110096-tragediya-filosofii/?chapter=chapter_24).
Fichte contrasts felt resistance with the inferred object. Roughness
and hardness occur among his examples. Their correlation with kinds
and the separate use of movement are our sample restrictions.
-/

@[expose] public section
namespace Philosophy.Critiques.Bulgakov.Fichte

/-- Distinguish naming the self's place from performing the further act. -/
structure Position where
  self : Bool
  opposes : Bool

def opposite (p : Position) : Option Bool :=
  if p.opposes then some (!p.self) else none

/-- The bare position leaves open whether the other place is posited. -/
theorem self_alone : ¬ Recovers Position.self opposite :=
  no_recovery ⟨false, false⟩ ⟨false, true⟩ rfl (by decide)

/-- Once opposition is given, varying the self's place also varies its
opposite. Neither input on its own gives the result on every case. -/
theorem opposition_rule :
    Recovers (fun p : Position => (p.self, p.opposes)) opposite ∧
    ¬ Recovers Position.self opposite ∧ ¬ Recovers Position.opposes opposite ∧
    ∀ p, p.opposes = true → opposite p = some (!p.self) := by
  refine ⟨⟨fun x => if x.2 then some (!x.1) else none, fun _ => rfl⟩, self_alone,
    no_recovery ⟨false, true⟩ ⟨true, true⟩ rfl (by decide), ?_⟩
  intro p h
  simp [opposite, h]

inductive Kind where
  | grass | insect
  deriving DecidableEq

/-- Every encounter here is already a case of resistance. A witness
to a check does not by itself specify the object. -/
structure Encounter where
  self : Bool
  moves : Bool
  kind : Kind

def contrast (e : Encounter) := (e.self, opposite ⟨e.self, true⟩)

def observed (e : Encounter) := (contrast e, e.moves)

/-- A local restriction on the sample, open to direct counterexamples. -/
def Diagnostic (e : Encounter) : Prop :=
  e.moves = true ↔ e.kind = .insect

abbrev Sample := {e : Encounter // Diagnostic e}

def grass : Sample := ⟨⟨false, false, .grass⟩, by simp [Diagnostic]⟩
def insect : Sample := ⟨⟨false, true, .insect⟩, by simp [Diagnostic]⟩

/-- Compare two live kinds with opposition and a check already granted.
Movement distinguishes the sample. Allow a still insect and it fails. -/
theorem check_and_content :
    ¬ Recovers (fun e : Sample => contrast e.val) (fun e => e.val.kind) ∧
    Recovers (fun e : Sample => observed e.val) (fun e => e.val.kind) ∧
    ¬ Recovers observed Encounter.kind := by
  refine ⟨no_recovery grass insect rfl (by decide),
    ⟨fun x => if x.2 then .insect else .grass, ?_⟩,
    no_recovery grass.val ⟨false, false, .insect⟩ rfl (by decide)⟩
  rintro ⟨⟨s, m, k⟩, h⟩
  change (m = true ↔ k = .insect) at h
  cases m <;> cases k <;> first | rfl | exact absurd h (by decide)

/-- The same subject encounters a still object in every case. Vary how
the resistance feels. The admissible profiles are a local hypothesis. -/
structure Touch where
  hard : Bool
  rough : Bool
  kind : Kind

def still (t : Touch) : Encounter := ⟨false, false, t.kind⟩

def feel (t : Touch) := (t.hard, t.rough)

def Calibrated (t : Touch) : Prop :=
  (t.hard || t.rough) = true ↔ t.kind = .insect

abbrev Tactile := {t : Touch // Calibrated t}

def smoothGrass : Tactile := ⟨⟨false, false, .grass⟩, by simp [Calibrated]⟩
def hardInsect : Tactile := ⟨⟨true, false, .insect⟩, by simp [Calibrated]⟩
def roughInsect : Tactile := ⟨⟨false, true, .insect⟩, by simp [Calibrated]⟩

/-- Opposition and movement stay fixed. In the sample, neither felt
feature suffices alone. Outside it even their conjunction can fail. -/
theorem felt_resistance :
    (∀ x y, observed (still x) = observed (still y)) ∧
    ¬ Recovers (fun t : Tactile => t.val.hard) (fun t => t.val.kind) ∧
    ¬ Recovers (fun t : Tactile => t.val.rough) (fun t => t.val.kind) ∧
    Recovers (fun t : Tactile => feel t.val) (fun t => t.val.kind) ∧
    ¬ Recovers feel Touch.kind := by
  refine ⟨fun _ _ => rfl,
    no_recovery smoothGrass roughInsect rfl (by decide),
    no_recovery smoothGrass hardInsect rfl (by decide),
    ⟨fun x => if x.1 || x.2 then .insect else .grass, ?_⟩,
    no_recovery smoothGrass.val ⟨false, false, .insect⟩ rfl (by decide)⟩
  rintro ⟨⟨a, b, k⟩, h⟩
  change (a || b) = true ↔ k = .insect at h
  cases a <;> cases b <;> cases k <;> first | rfl | exact absurd h (by decide)

end Philosophy.Critiques.Bulgakov.Fichte
