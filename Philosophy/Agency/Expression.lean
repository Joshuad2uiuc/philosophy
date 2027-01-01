module

public import Philosophy.Agency.List

/-!
# What survives projection of an entire history?

Christian List, *What’s wrong with the consequence argument?* (manuscript
of 16 July 2019), §9, p. 19 n. 20, singles out inverse images of sets of
agential histories. We test when an agential predicate can *represent* a
physical one on lawful paths. Each truth predicate stays on its own type.

The six paths in the earlier figures permit every such representation.
That is compatible with a shared agential past. As an additional test of
our own we add one physical path whose complete projection duplicates
the first. This hides a physical fact without changing the possible
agential paths, including the alternatives for X.
-/

@[expose] public section
namespace Philosophy.Agency.Expression

open Philosophy.Agency.Histories
open Philosophy.Arguments.ConsequenceArgument.Reconstruction.Levels

variable {H K X A : Type} {n : Nat}

/-- Only behaviour on lawful paths matters. The representing predicate
can be extended arbitrarily outside the projected image. -/
def Pullback (σ : X → A) (run : H → Path n X) (p : Path n X → Prop) : Prop :=
  ∃ q : Path n A → Prop, ∀ r, Lawful run r → (p r ↔ q (σ ∘ r))

theorem pullback_iff (σ : X → A) (run : H → Path n X) (p : Path n X → Prop) :
    Pullback σ run p ↔
      ∀ h k, project σ run h = project σ run k → (p (run h) ↔ p (run k)) := by
  change Pullback σ run p ↔ ∀ h k, project σ run h = project σ run k →
    ((p ∘ run) h ↔ (p ∘ run) k)
  rw [← descends_iff_constant]
  constructor
  · rintro ⟨q, rep⟩
    exact ⟨q, fun h => rep (run h) ⟨h, rfl⟩⟩
  · rintro ⟨q, rep⟩
    refine ⟨q, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact rep h

/-- A new path index can preserve every possibility when it adds
no path to the image. -/
theorem possible_iff (u : H → Path n A) (v : K → Path n A)
    (image : ∀ r, Lawful u r ↔ Lawful v r) (h : H) (k : K) (same : u h = v k)
    (t : Fin n) (p : Path n A → Prop) :
    Possible u t h p ↔ Possible v t k p := by
  constructor
  · rintro ⟨i, e, yes⟩
    obtain ⟨j, eq⟩ := (image (u i)).mp ⟨i, rfl⟩
    exact ⟨j, by rw [eq, ← same, e], eq.symm ▸ yes⟩
  · rintro ⟨j, e, yes⟩
    obtain ⟨i, eq⟩ := (image (v j)).mpr ⟨j, rfl⟩
    exact ⟨i, by rw [eq, same, e], eq.symm ▸ yes⟩

open Philosophy.Agency.List
open Track

theorem six_paths (e : Endpoint) (p : Path 5 Point → Prop) : Pullback (cell e) physical p := by
  apply (pullback_iff ..).mpr
  intro h k eq
  rw [(distinct_paths e h k).mp eq]

namespace Extra

/-- The extra index none tags a genuinely different physical history. -/
abbrev Index := Option Track
abbrev Marked := Index × Time

def run (i : Index) (t : Time) : Marked := (i, t)
def view (e : Endpoint) (p : Marked) := cell e (p.1.getD h1, p.2)
def tag (r : Path 5 Marked) : Prop := (r t1).1 = none

theorem deterministic : Deterministic run := by
  intro t i j same
  have e : i = j := congrArg Prod.fst (congrFun same ⟨t, Nat.le_refl _⟩)
  exact congrArg run e

theorem same_image (e : Endpoint) (r : Path 5 Cell) :
    Lawful (agential e) r ↔ Lawful (project (view e) run) r := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨some h, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.getD h1, rfl⟩

theorem hidden (e : Endpoint) : ¬Pullback (view e) run tag := by
  intro h
  have impossible := ((pullback_iff ..).mp h none (some h1) rfl).mp rfl
  cases impossible

/-- A third physical continuation of the shared agential prefix now
duplicates h1's whole projected history. The alternatives from the
figures survive unchanged, but the tag has no agential representative. -/
theorem preserved_split (e : Endpoint) :
    Deterministic run ∧ ¬Pullback (view e) run tag ∧
    Alternatives (project (view e) run) t3 (some h1) actionX := by
  have carry := possible_iff _ _ (same_image e) h1 (some h1) rfl t3
  have both := (figures e).2.2.1
  exact ⟨deterministic, hidden e, (carry _).mp both.1, (carry _).mp both.2⟩

end Extra

end Philosophy.Agency.Expression
end
