module

public import Philosophy.Arguments.DivineExistence.Anselm
public import Philosophy.Arguments.DivineExistence.Fifth
public import Philosophy.Arguments.DivineExistence.Leibniz
public import Philosophy.Arguments.Ontological.ScottKB

/-!
# Cleanthes on conceiving absence

Hume, [Dialogues concerning Natural Religion](https://davidhume.org/texts/d/9),
IX.5–7, KS 189–190. Cleanthes replies to Demea. The four cross-applications
and the alternative scopes of the denial are our tests.

* IX.5–6 links demonstration to contradiction in the contrary, then appeals
  to distinct conceivability. We grant the critic a particularly strong
  reading of the denial, a situation with no bearer. Moving from a thought
  to an alternative in a given model needs a further assumption.
* IX.7 presses for equal treatment of matter and deity in assessing
  conceivable changes. Inspired by the example of the particles, we test
  the weaker demand that each candidate can separately be lost. Candidates
  here are possible occupants of a description. We make no claim about
  the composition of matter or Hume's own endorsement of a modal semantics.

In particular, losing a qualification need not mean ceasing to exist.
The individuals in the fixed domain of Scott KB always remain in the domain.
-/

@[expose] public section
namespace Philosophy.Critiques.Ontological.Hume

open Philosophy.Arguments.DivineExistence
open Philosophy.Arguments.Ontological

variable {W I S C F : Type}

/-- One admitted situation without any bearer. -/
def Gap (allowed : W → Prop) (fits : I → W → Prop) : Prop :=
  ∃ w, allowed w ∧ ¬ ∃ x, fits x w

/-- For every candidate there is an admitted situation where it fails. -/
def Separate (allowed : W → Prop) (fits : I → W → Prop) : Prop :=
  ∀ x, ∃ w, allowed w ∧ ¬ fits x w

theorem separate_of_gap {allowed : W → Prop} {fits : I → W → Prop}
    (gap : Gap allowed fits) : Separate allowed fits := by
  obtain ⟨w, ok, empty⟩ := gap
  exact fun x => ⟨w, ok, fun h => empty ⟨x, h⟩⟩

/-- The critic needs a bridge. Only thoughts independently accepted as
distinct must be matched, and only the presence of some bearer must agree. -/
def Match (distinct : S → Prop) (pictured : I → S → Prop)
    (allowed : W → Prop) (fits : I → W → Prop) : Prop :=
  ∀ s, distinct s → ∃ w, allowed w ∧ ((∃ x, pictured x s) ↔ ∃ x, fits x w)

theorem transfer_gap {distinct : S → Prop} {pictured : I → S → Prop}
    {allowed : W → Prop} {fits : I → W → Prop}
    (sound : Match distinct pictured allowed fits) (denial : Gap distinct pictured) :
    Gap allowed fits := by
  obtain ⟨s, clear, empty⟩ := denial
  obtain ⟨w, ok, same⟩ := sound s clear
  exact ⟨w, ok, fun h => empty (same.mpr h)⟩

/-! ## One situation without any bearer -/

/-- Re-evaluate actuality as depicted while retaining the same comparison
of contents. Anselm II imposes no such re-evaluation rule. -/
def asDepicted (m : Anselm.Reading C I S) (s : S) : Anselm.Reading C I S :=
  { m with actual := m.depicts s }

open Anselm in
theorem denial_anselm (m : Reading C I S) {c : C} (top : Maximal m c)
    (picture : Envision m) (rank : RealityRank m) (denial : CanDeny m c) :
    Realized m c ∧ ∃ s, m.imagines s ∧ ¬ Realized (asDepicted m s) c ∧
      ¬ (Envision (asDepicted m s) ∧ RealityRank (asDepicted m s)) := by
  obtain ⟨s, imagined, absent⟩ := denial
  exact ⟨realized_of_maximal m picture rank top, s, imagined, absent,
    fun h => absent (realized_of_maximal (asDepicted m s) h.1 h.2 top)⟩

open Fifth in
/-- Under the remaining Cartesian premises even one admitted gap rules
out moving from clarity to a possible instance. -/
theorem denial_descartes (d : Model W I F) (meaning : semantics d) (all : supreme d)
    (perfect : existencePerfect d) (clear : d.clear) (stable : essential d)
    (denial : Gap (fun _ => True) (exemplifies d)) : ¬ realization d := by
  intro bridge
  obtain ⟨x, fixed⟩ := common_bearer d meaning all perfect clear bridge stable
  obtain ⟨w, _, empty⟩ := denial
  exact empty ⟨x, fixed w⟩

/-- Keep the old presence table and take its populated world as actual. -/
def populated : Leibniz.Frame Bool Bool Leibniz.Quality :=
  { Leibniz.exampleFrame false with here := true }

open Leibniz in
theorem denial_leibniz :
    assumptions populated ∧ actual populated ∧
    Gap (fun _ => True) (fun x w => bears populated (perfection populated) w x) ∧
    ¬ existenceBridge (exampleFrame false) := by
  obtain ⟨test, pos, ep, _, _, broken, missing⟩ := countermodel_without_existence_bridge
  have bridge : existenceBridge populated := fun _ _ _ _ => .inr (.inl rfl)
  have stable : stability populated := by
    intro q _ _ _ _ live h
    cases q with
    | being => exact live
    | wisdom => exact h
    | ignorance => exact h
  exact ⟨⟨test, pos, ep, bridge, stable⟩, actual_of_analysis populated test pos ep bridge stable,
    ⟨false, trivial, missing⟩, broken⟩

open ScottKB in
/-- Even the reduced Scott proof bars a gap at any accessible world.
A5 is the premise that counts necessary existence as positive. -/
theorem denial_scott {r : Access W} {p : Positive W I} {w : W}
    (exclusive : A1a p) (upward : A2 r p) (god : A3 p) (sym : B r)
    (denial : Gap (r w) (G p)) : ¬ A5 r p := by
  rintro a5
  obtain ⟨v, edge, empty⟩ := denial
  exact empty (reduced_t3 exclusive upward god a5 sym w v edge)

/-! ## Each candidate can fail separately -/

/-- In each imagined situation the maximal content has a bearer.
The lower content occurs only in the second situation. -/
def rotating : Anselm.Reading Bool Bool Bool :=
  { Anselm.exampleReading false false with
    depicts := fun s i c => i = s ∧ (c = true ∨ s = true) }

open Anselm in
theorem separate_anselm :
    Envision rotating ∧ RealityRank rotating ∧ Maximal rotating true ∧
    Realized rotating true ∧ Separate rotating.imagines (fun x s => rotating.depicts s x true) ∧
    ¬ CanDeny rotating true := by
  have setup : Envision rotating ∧ RealityRank rotating ∧ Maximal rotating true ∧
      StableCandidate rotating ∧ AbsenceRank rotating := by
    simp [Envision, RealityRank, Maximal, StableCandidate, AbsenceRank, CanPicture,
      CanDeny, Realized, rotating, exampleReading, Bool.forall_bool, Bool.exists_bool]
  obtain ⟨picture, rank, top, candidate, second⟩ := setup
  refine ⟨picture, rank, top, realized_of_maximal rotating picture rank top, ?_,
    absence_inconceivable_of_maximal rotating candidate second top⟩
  intro x
  exact ⟨!x, trivial, fun h => by cases x <;> cases h.1⟩

open Fifth in
/-- No appeal to essential possession is needed to secure the continued
existence of one bearer. Essential possession also secures its role. -/
theorem separate_descartes (d : Model W I F) (meaning : semantics d) (all : supreme d)
    (perfect : existencePerfect d) (clear : d.clear) (bridge : realization d) :
    ¬ Separate (fun _ => True) d.existsAt ∧
    (essential d → ¬ Separate (fun _ => True) (exemplifies d)) := by
  obtain ⟨w, x, instanceAt⟩ := bridge clear
  have live := exists_everywhere_of_exemplifies d meaning all perfect instanceAt
  constructor
  · intro each
    obtain ⟨v, _, lost⟩ := each x
    exact lost (live v)
  · intro stable each
    obtain ⟨v, _, lost⟩ := each x
    exact lost (stable x w instanceAt v (live v))

open Leibniz.Quality in
/-- Two wise candidates and an ignorant one are present here. Each other
situation retains just one wise candidate. -/
def overlap : Leibniz.Frame (Option Bool) (Option Bool) Leibniz.Quality where
  here := none
  present w x := w = none ∨ w = x
  has q w x := match q with
    | being => w = none ∨ w = x
    | wisdom => x ≠ none
    | ignorance => x = none
  positive := (Leibniz.exampleFrame true).positive
  unlimited := (Leibniz.exampleFrame true).unlimited
  decomposes := (Leibniz.exampleFrame true).decomposes
  opposed := (Leibniz.exampleFrame true).opposed
  existence := being

open Leibniz in
/-- Any compatible list in the original example still has a witness
here. Thus the original test for incompatible lists suffices. -/
theorem overlap_analysis : analysis overlap := by
  intro features failure
  apply example_analysis true features
  rintro ⟨w, x, _, all⟩
  apply failure
  refine ⟨none, (if x then some true else none), .inl rfl, ?_⟩
  intro q h
  have has := all q h
  cases q with
  | being => exact .inl rfl
  | wisdom =>
    change x = true at has
    rw [has]
    exact fun h => by cases h
  | ignorance =>
    change x = false at has
    rw [has]
    rfl

open Leibniz in
/-- If every situation has a perfect bearer, the transfer to actuality
turns each such bearer into an actual one. Uniqueness here would thus
secure the same bearer throughout. -/
theorem fixed_of_unique (f : Frame W I F) (rules : assumptions f)
    (occupied : ∀ w, ∃ x, bears f (perfection f) w x)
    (unique : ∀ x y, bears f (perfection f) f.here x → bears f (perfection f) f.here y → x = y) :
    ∃ x, ∀ w, bears f (perfection f) w x := by
  obtain ⟨test, pos, ep, bridge, stable⟩ := rules
  obtain ⟨x, hx⟩ := actual_of_analysis f test pos ep bridge stable
  refine ⟨x, fun w => ?_⟩
  obtain ⟨y, hy⟩ := occupied w
  have live := bridge w y hy.1 (hy.2 _ ep)
  have eq := unique x y hx ⟨live, fun q h => stable q w y h hy.1 live (hy.2 q h)⟩
  exact eq.symm ▸ hy

open Leibniz in
theorem separate_leibniz :
    assumptions overlap ∧ actual overlap ∧
    (∀ w, ∃ x, bears overlap (perfection overlap) w x) ∧
    Separate (fun _ => True) (fun x w => bears overlap (perfection overlap) w x) := by
  have occupied : ∀ w, ∃ x, bears overlap (perfection overlap) w x := by
    intro w
    obtain ⟨x, live⟩ : ∃ x : Bool, overlap.present w (some x) := by
      cases w with
      | none => exact ⟨false, .inl rfl⟩
      | some b => exact ⟨b, .inr rfl⟩
    refine ⟨some x, live, ?_⟩
    intro q h
    cases q with
    | being => exact live
    | wisdom => exact fun h => by cases h
    | ignorance => exact (h.1 rfl).elim
  obtain ⟨pos, ep, _⟩ := example_shared_premises true
  have bridge : existenceBridge overlap := fun _ _ _ _ => .inl rfl
  have stable : stability overlap := by
    intro q _ _ _ _ h k
    cases q with
    | being => exact h
    | wisdom => exact k
    | ignorance => exact k
  refine ⟨⟨overlap_analysis, pos, ep, bridge, stable⟩,
    actual_of_analysis overlap overlap_analysis pos ep bridge stable, occupied, ?_⟩
  rintro (_ | x)
  · exact ⟨some false, trivial, fun h => by cases h.1 <;> contradiction⟩
  · exact ⟨some (!x), trivial, fun h => by
      have live := h.1
      cases x <;> simp [overlap] at live⟩

open ScottKB in
/-- A candidate cannot lose Godlikeness along an edge in full Scott KB.
The global test can still pass across disconnected components. -/
theorem separate_scott {r : Access W} {p : Positive W I}
    (sc : Scott r p) (sym : B r) (w : W) :
    ¬ Separate (r w) (G p) ∧
    (let q := pointed (fun b : Bool => b)
     Scott Eq q ∧ B (@Eq Bool) ∧ valid (ex (G q)) ∧ Separate (fun _ => True) (G q)) := by
  constructor
  · intro each
    obtain ⟨x, gx⟩ := godlike_exists sc sym w
    obtain ⟨v, edge, absent⟩ := each x
    exact absent (modal_collapse sc sym (G p x) w gx v edge)
  · obtain ⟨model, frame, _⟩ := two_world_model
    refine ⟨model, frame, godlike_exists model frame, ?_⟩
    intro x
    exact ⟨!x, trivial, fun g => by
      have eq : x = !x := g (fun y _ => y = !x) rfl
      cases x <;> cases eq⟩

end Philosophy.Critiques.Ontological.Hume
end
