module

public import Std

/-!
# Jackson — Mary’s room

When Mary first sees red, does she learn a new fact about what others experienced before she
left the room?
-/

@[expose] public section
namespace Philosophy.Arguments.Mary

/-!
Mary's judgment about the earlier experiences of other people.
A scenario can be epistemically open without being metaphysically possible.
Physical and phenomenal presentations of a claim may therefore differ.
-/
namespace Reconstruction
variable {S P Q : Type}

def Knows (options claim : S → Prop) := ∀ s, options s → claim s

def Complete (physics : S → P) (actual : S) (before : S → Prop) :=
  ∀ s, before s → physics s = physics actual

/-- "All physical facts" here includes every true test of the physical
profile, including negative and relational tests encoded in the profile. -/
theorem completeness_iff (physics : S → P) (actual : S) (before : S → Prop) :
    Complete physics actual before ↔
    ∀ f : P → Prop, f (physics actual) → Knows before (fun s => f (physics s)) := by
  constructor
  · exact fun h f truth s hs => Eq.mpr (congrArg f (h s hs)) truth
  · exact fun tests => tests (fun p => p = physics actual) rfl

def After (own : S → Q) (actual : S) (before : S → Prop) :=
  fun s => before s ∧ own s = own actual

def Learns (own : S → Q) (actual : S) (before target : S → Prop) :=
  Knows (After own actual before) target ∧ ¬ Knows before target

/-- Experiencing a quality fixes a claim about others only when every
open scenario matching Mary's own experience agrees on the claim. -/
theorem learning_iff (own : S → Q) (actual : S) (before target : S → Prop) :
    Learns own actual before target ↔
    (∃ s, before s ∧ ¬ target s) ∧
    ∀ s, before s → own s = own actual → target s := by
  constructor
  · rintro ⟨after, prior⟩
    refine ⟨Classical.byContradiction ?_, fun s hs e => after s ⟨hs, e⟩⟩
    exact fun no => prior fun s hs => Classical.byContradiction fun h => no ⟨s, hs, h⟩
  · rintro ⟨⟨s, hs, neg⟩, support⟩
    exact ⟨fun v h => support v h.1 h.2, fun k => neg (k s hs)⟩

/-- A deliberately coarse individuation of facts by agreement on genuine
possibilities. Cognitive significance can be finer than this equivalence. -/
def SameFact (possible f g : S → Prop) := ∀ s, possible s → (f s ↔ g s)

def OldFact (possible before target : S → Prop) :=
  ∃ earlier, Knows before earlier ∧ SameFact possible earlier target

def PhysicalCopy (physics : S → P) (possible before target : S → Prop) :=
  ∃ f : P → Prop, Knows before (fun s => f (physics s)) ∧
    SameFact possible (fun s => f (physics s)) target

def FixedByPhysics (physics : S → P) (possible target : S → Prop) :=
  ∀ s t, possible s → possible t → physics s = physics t → (target s ↔ target t)

/-- Two different criteria for already possessing a fact. An arbitrary
earlier presentation can ignore impossible open scenarios. -/
theorem old_fact_iff (possible before target : S → Prop) :
    OldFact possible before target ↔
    ∀ s, before s → possible s → target s := by
  constructor
  · rintro ⟨old, known, same⟩ s hs real
    exact (same s real).mp (known s hs)
  · intro h
    exact ⟨fun s => before s ∨ target s, fun _ hs => Or.inl hs,
      fun s real => ⟨fun q => q.elim (fun hs => h s hs real) id, Or.inr⟩⟩

/-- For a true target and a complete dossier, having a prior *physical*
presentation of the fact amounts to invariance across physical duplicates. -/
theorem physical_copy_iff {physics : S → P} {actual : S} {possible before target : S → Prop}
    (complete : Complete physics actual before) (real : possible actual) (yes : target actual) :
    PhysicalCopy physics possible before target ↔ FixedByPhysics physics possible target := by
  constructor
  · rintro ⟨f, _, same⟩ s t hs ht eq
    apply Iff.trans (same s hs).symm
    change f (physics s) ↔ target t
    rw [eq]
    exact same t ht
  · intro fixed
    let f := fun p => ∃ s, possible s ∧ physics s = p ∧ target s
    refine ⟨f, (completeness_iff _ _ _).mp complete f ⟨actual, real, rfl, yes⟩, ?_⟩
    intro t ht
    constructor
    · rintro ⟨s, hs, eq, yes⟩
      exact (fixed s t hs ht eq).mp yes
    · exact fun yes => ⟨t, ht, rfl, yes⟩

theorem new_fact_argument {physics : S → P} {actual : S} {possible before target : S → Prop}
    {own : S → Q} (complete : Complete physics actual before) (real : possible actual)
    (openActual : before actual) (after : Knows (After own actual before) target)
    (novel : ¬ OldFact possible before target) :
    ¬ FixedByPhysics physics possible target := by
  intro fixed
  have truth := after actual ⟨openActual, rfl⟩
  obtain ⟨f, known, same⟩ := (physical_copy_iff complete real truth).mpr fixed
  exact novel ⟨fun s => f (physics s), known, same⟩

/-- A bridge from epistemic alternatives to metaphysical ones. Only the
physical profile and this target must be jointly realizable. -/
def Realizable (physics : S → P) (possible before target : S → Prop) :=
  ∀ s, before s → ∃ t, possible t ∧ physics t = physics s ∧ (target t ↔ target s)

def DuplicateAgainst (physics : S → P) (possible target : S → Prop) (actual : S) :=
  ∃ t, possible t ∧ physics t = physics actual ∧ ¬ target t

theorem duplicate_argument {physics : S → P} {actual : S} {possible before target : S → Prop}
    {own : S → Q} (complete : Complete physics actual before)
    (bridge : Realizable physics possible before target)
    (learn : Learns own actual before target) :
    DuplicateAgainst physics possible target actual := by
  obtain ⟨s, hs, no⟩ := ((learning_iff _ _ _ _).mp learn).1
  obtain ⟨t, ht, eq, same⟩ := bridge s hs
  exact ⟨t, ht, eq.trans (complete s hs), fun yes => no (same.mp yes)⟩

/-- Given a genuine open actual case and successful learning
of a true target, the target-specific lift condition is exactly the
controversial negative duplicate claim when Mary learns. -/
theorem bridge_cost {physics : S → P} {actual : S} {possible before target : S → Prop}
    {own : S → Q} (complete : Complete physics actual before)
    (real : possible actual) (openActual : before actual)
    (learn : Learns own actual before target) :
    Realizable physics possible before target ↔
    DuplicateAgainst physics possible target actual := by
  constructor
  · exact fun bridge => duplicate_argument complete bridge learn
  · rintro ⟨t, ht, eq, neg⟩ s hs
    have yes := learn.1 actual ⟨openActual, rfl⟩
    by_cases h : target s
    · exact ⟨actual, real, (complete s hs).symm, ⟨fun _ => h, fun _ => yes⟩⟩
    · exact ⟨t, ht, eq.trans (complete s hs).symm,
        ⟨fun tt => False.elim (neg tt), fun ss => False.elim (h ss)⟩⟩

/-- If every epistemic option is possible then a new judgment also gives
a new fact on this coarse criterion. -/
theorem genuine_gain {actual : S} {possible before target : S → Prop} {own : S → Q}
    (genuine : ∀ s, before s → possible s) (learn : Learns own actual before target) :
    ¬ OldFact possible before target :=
  fun old => learn.2 fun s hs => (old_fact_iff _ _ _).mp old s hs (genuine s hs)

/-- Three coordinates describe the completed physical dossier, Mary's
first response, and others' earlier experiences. A bit represents each
class of equivalent values. No issue about a change of date is encoded. -/
structure Case where
  brain : Bool
  own : Bool
  others : Bool

def tomato : Case := ⟨true, true, true⟩
def inverse : Case := ⟨true, false, false⟩
def outsider : Case := ⟨true, true, false⟩
def targetRed (s : Case) := s.others = true
def dossier (s : Case) := s.brain = true
def matched (s : Case) := s.own = s.others
def room (s : Case) := dossier s ∧ matched s
def identityView (s : Case) := matched s ∧ s.others = s.brain

theorem shared_evidence :
    room tomato ∧ Complete Case.brain tomato room ∧
    Learns Case.own tomato room targetRed := by
  refine ⟨⟨rfl, rfl⟩, fun _ h => h.1,
    (learning_iff _ _ _ _).mpr ⟨⟨inverse, ⟨rfl, rfl⟩, Bool.false_ne_true⟩, ?_⟩⟩
  exact fun _ h eq => h.2.symm.trans eq

/-- The same conclusion about others is learned as a judgment. Its
physical equivalent is already known on the identity interpretation. -/
theorem old_fact_new_way :
    Learns Case.own tomato room targetRed ∧
    Knows room dossier ∧ SameFact identityView dossier targetRed ∧
    OldFact identityView room targetRed ∧
    FixedByPhysics Case.brain identityView targetRed ∧
    ¬ Realizable Case.brain identityView room targetRed ∧
    ¬ DuplicateAgainst Case.brain identityView targetRed tomato := by
  obtain ⟨openA, complete, learn⟩ := shared_evidence
  have real : identityView tomato := ⟨rfl, rfl⟩
  have prior : Knows room dossier := fun _ h => h.1
  have same : SameFact identityView dossier targetRed :=
    fun _ h => ⟨fun h1 => h.2.trans h1, fun h2 => h.2.symm.trans h2⟩
  have fixed := (physical_copy_iff complete real (show targetRed tomato from rfl)).mp
    ⟨fun p => p = true, prior, same⟩
  have no : ¬ DuplicateAgainst Case.brain identityView targetRed tomato := by
    rintro ⟨s, hs, eq, neg⟩
    exact neg ((fixed s tomato hs real eq).mpr rfl)
  exact ⟨learn, prior, same, ⟨dossier, prior, same⟩, fixed,
    fun h => no ((bridge_cost complete real openA learn).mp h), no⟩

/-- Make the inverse case a genuine possibility while leaving every
coordinate, the evidence and the update unchanged. -/
theorem new_fact_reading :
    Learns Case.own tomato room targetRed ∧
    ¬ OldFact matched room targetRed ∧
    Realizable Case.brain matched room targetRed ∧
    DuplicateAgainst Case.brain matched targetRed tomato ∧
    ¬ FixedByPhysics Case.brain matched targetRed := by
  obtain ⟨openA, complete, learn⟩ := shared_evidence
  have real : matched tomato := rfl
  have genuine : ∀ s, room s → matched s := fun _ h => h.2
  have newFact := genuine_gain genuine learn
  have bridge : Realizable Case.brain matched room targetRed :=
    fun s h => ⟨s, h.2, rfl, Iff.rfl⟩
  exact ⟨learn, newFact, bridge, duplicate_argument complete bridge learn,
    new_fact_argument complete real openA learn.1 newFact⟩

/-- Without the shared-response assumption, inspecting one's own
experience can leave others' experience unsettled. -/
theorem other_minds :
    Complete Case.brain tomato dossier ∧
    Learns Case.own tomato dossier (fun s => s.own = true) ∧
    ¬ Knows (After Case.own tomato dossier) targetRed ∧
    ¬ Learns Case.own tomato dossier targetRed := by
  have no : ¬ Knows (After Case.own tomato dossier) targetRed :=
    fun k => Bool.false_ne_true (k outsider ⟨rfl, rfl⟩)
  exact ⟨fun _ h => h, ⟨fun _ h => h.2, fun k => Bool.false_ne_true (k inverse rfl)⟩,
    no, fun h => no h.1⟩

/-- Recognition on two unlabelled swatches and direct acquaintance via
samples are independent resources beyond the propositional alternatives. -/
structure Repertoire where
  classify : Bool → Bool
  samples : List Bool

def CanSort (r : Repertoire) := ∀ swatch, r.classify swatch = swatch
def Acquainted (r : Repertoire) := true ∈ r.samples
def start : Repertoire := ⟨fun _ => false, []⟩
def practice (skill contact : Bool) : Repertoire :=
  ⟨(fun swatch => skill && swatch), if contact then [true] else []⟩

def decided (s : Case) := s = tomato

theorem resources_only (skill contact : Bool) :
    ¬ CanSort start ∧ ¬ Acquainted start ∧
    (CanSort (practice skill contact) ↔ skill = true) ∧
    (Acquainted (practice skill contact) ↔ contact = true) ∧
    decided tomato ∧ Complete Case.brain tomato decided ∧
    (∀ f, Knows (After Case.own tomato decided) f ↔ Knows decided f) := by
  refine ⟨fun h => Bool.false_ne_true (h true), (by simp [Acquainted, start]),
    ?_, ?_, rfl, ?_, ?_⟩
  · constructor
    · intro h
      have ht := h true
      simpa [practice] using ht
    · rintro rfl x
      simp [practice]
  · cases contact <;> simp [Acquainted, practice]
  · intro s hs
    change s = tomato at hs
    subst s
    rfl
  · intro f
    constructor
    · intro h s hs
      change s = tomato at hs
      subst s
      exact h _ ⟨rfl, rfl⟩
    · exact fun h s hs => h s hs.1

/-- A diagnostic for the coarse identity criterion. A duplicate may
reverse the target but fail Mary's shared-response constraint. The lift
preserves the dossier and the target, not all of the scenario. -/
def uneven (s : Case) := identityView s ∨ s.own ≠ s.others

theorem old_without_physical_copy :
    Learns Case.own tomato room targetRed ∧
    OldFact uneven room targetRed ∧
    Realizable Case.brain uneven room targetRed ∧
    DuplicateAgainst Case.brain uneven targetRed tomato ∧
    ¬ PhysicalCopy Case.brain uneven room targetRed := by
  obtain ⟨openA, complete, learn⟩ := shared_evidence
  have real : uneven tomato := Or.inl ⟨rfl, rfl⟩
  have other : uneven outsider := Or.inr (Ne.symm Bool.false_ne_true)
  have dup : DuplicateAgainst Case.brain uneven targetRed tomato :=
    ⟨outsider, other, rfl, Bool.false_ne_true⟩
  refine ⟨learn, (old_fact_iff _ _ _).mpr ?_, (bridge_cost complete real openA learn).mpr dup,
    dup, ?_⟩
  · rintro s h (fit | mismatch)
    · exact fit.2.trans h.1
    · exact False.elim (mismatch h.2)
  · intro copy
    have fixed := (physical_copy_iff complete real (show targetRed tomato from rfl)).mp copy
    exact Bool.false_ne_true ((fixed outsider tomato other real rfl).mpr rfl)

end Reconstruction

end Philosophy.Arguments.Mary
end
