module

public import Philosophy.Agency.Histories

/-!
# The six paths of List’s Figures 1 and 2

Christian List, “Free Will, Determinism, and the Possibility of Doing
Otherwise” (2014), §4, Figures 1–2. We follow the diagram in the author's
manuscript, pp. 16–17. Index the physical paths from left to right at
time 1, and the five columns from the left, excluding the time labels.
Each physical point is identified by path and time. Its agential state
is the entire rectangular cell, so the row is retained too.

The dashed continuation of the leftmost path exits the displayed grid.
No final point for that path is read off the page. The table records
this as `none`. Every result below allows an arbitrary assignment to
the missing endpoint, including leaving it outside.

List says a proposition separating the continuations *could* concern
an action. We stipulate one such reading, doing X at time 4 exactly
when the first column is reached. No alternative is assumed to be
under the agent’s control. Compare the additional success-if-tried
condition discussed in the author's manuscript, §4 n. 32.
-/

@[expose] public section
namespace Philosophy.Agency.List

open Philosophy.Agency.Histories
open Philosophy.Agency.Realization
open Philosophy.Arguments.MultipleRealizability.Reconstruction
open Philosophy.Arguments.ConsequenceArgument.Reconstruction
open Philosophy.Arguments.ConsequenceArgument.Reconstruction.Levels

inductive Track where
  | h1 | h2 | h3 | h4 | h5 | h6
  deriving DecidableEq, Repr

inductive Column where
  | c1 | c2 | c3 | c4 | c5
  deriving DecidableEq, Repr

open Track Column

abbrev Time := Fin 5
abbrev t1 : Time := 0
abbrev t2 : Time := 1
abbrev t3 : Time := 2
abbrev t4 : Time := 3
abbrev t5 : Time := 4

abbrev Point := Track × Time
abbrev Cell := Time × Option Column
abbrev Endpoint := Option Column

def physical (h : Track) (t : Time) : Point := (h, t)

/-- Each vector lists the time-1 through time-5 columns of a path. -/
def recorded : Track → Vector (Option Column) 5
  | h1 => #v[some c3, some c2, some c2, some c1, none]
  | h2 => #v[some c3, some c2, some c2, some c2, some c1]
  | h3 => #v[some c3, some c3, some c3, some c3, some c2]
  | h4 => #v[some c4, some c4, some c4, some c4, some c3]
  | h5 => #v[some c4, some c4, some c4, some c4, some c4]
  | h6 => #v[some c4, some c4, some c4, some c5, some c5]

def cell (e : Endpoint) (p : Point) : Cell :=
  (p.2, (recorded p.1)[p.2].or e)

def agential (e : Endpoint) : Track → Path 5 Cell := project (cell e) physical

theorem physical_determinism : Deterministic physical := by
  intro t h k same
  have e : h = k := congrArg Prod.fst (congrFun same ⟨t, Nat.le_refl _⟩)
  exact congrArg physical e

theorem determined (t : Time) (h : Track) :
    DeterminismAt (physical h) (fun p => past t p = past t (physical h)) (Lawful physical) :=
  (deterministic_iff _).mp physical_determinism t h

/-- The two late observations identify the physical path even though
the initial agential observations need not. -/
def recover (r : Path 5 Cell) : Track :=
  match (r t4).2 with
  | some c1 => h1
  | some c2 => h2
  | some c3 => h3
  | some c4 => if (r t5).2 = some c3 then h4 else h5
  | some c5 => h6
  | none => h1

theorem complete_paths (e : Endpoint) (h : Track) :
    recover (agential e h) = h := by
  cases h <;> rfl

/-- The image contains exactly these six distinct paths. -/
theorem distinct_paths (e : Endpoint) (h k : Track) :
    agential e h = agential e k ↔ h = k := by
  constructor
  · intro eq
    simpa only [complete_paths] using congrArg recover eq
  · exact congrArg _

theorem same_past (e : Endpoint) :
    past t3 (agential e h1) = past t3 (agential e h2) := by
  funext s
  obtain ⟨i, le⟩ := s
  have cut : i = t1 ∨ i = t2 ∨ i = t3 := by
    change i.val ≤ 2 at le
    simp only [t1, t2, t3]
    omega
  rcases cut with rfl | rfl | rfl <;> rfl

/-- Exactly two continuations share this prefix. -/
theorem options (e : Endpoint) (h : Track) :
    past t3 (agential e h) = past t3 (agential e h1) ↔ h = h1 ∨ h = h2 := by
  constructor
  · intro same
    have third := congrArg Prod.snd (congrFun same ⟨t3, Nat.le_refl _⟩)
    cases h
    · exact .inl rfl
    · exact .inr rfl
    · exact False.elim ((by decide : some c3 ≠ some c2) third)
    all_goals exact False.elim ((by decide : some c4 ≠ some c2) third)
  · rintro (rfl | rfl)
    · rfl
    · exact (same_past e).symm

/-- This action reading is additional to the diagram. -/
def actionX (r : Path 5 Cell) : Prop := (r t4).2 = some c1

theorem action_possible (e : Endpoint) :
    Alternatives (agential e) t3 h1 actionX :=
  ⟨⟨h1, rfl, rfl⟩, ⟨h2, (same_past e).symm, by
    exact (by decide : some c2 ≠ some c1)⟩⟩

/-- The action is expressible on complete agential paths. No union of
classes determined by the time-3 agential past suffices to express it. -/
theorem action_not_settled (e : Endpoint) :
    Correlate (actionX ∘ agential e) (unions (agential e)) ∧
    ¬Correlate (actionX ∘ agential e) (unions (past t3 ∘ agential e)) := by
  constructor
  · exact (correlate_iff_descends _ _).mpr ⟨actionX, fun _ => Iff.rfl⟩
  · intro h
    have same := (descends_iff_constant _ _).mp ((correlate_iff_descends _ _).mp h)
      h1 h2 (same_past e)
    exact (by decide : some c2 ≠ some c1) (same.mp rfl)

/-- Changing the action reading can remove the alternative. Both paths
through this past enter one of the first two columns at time 4. -/
def entersLeft (r : Path 5 Cell) : Prop :=
  (r t4).2 = some c1 ∨ (r t4).2 = some c2

theorem coarse_action (e : Endpoint) :
    Necessary (past t3 ∘ agential e) h1 (entersLeft ∘ agential e) ∧
    ¬ Alternatives (agential e) t3 h1 entersLeft := by
  have necessary : Necessary (past t3 ∘ agential e) h1 (entersLeft ∘ agential e) := by
    intro k same
    rcases (options e k).mp same with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨necessary, ?_⟩
  rintro ⟨_, k, same, no⟩
  exact no (necessary k same)

/-- List’s compatibility claim on the supplied histories, including
the precise failure of unrestricted transfer across the two levels. -/
theorem figures (e : Endpoint) :
    Deterministic physical ∧
    Necessary (past t3 ∘ physical) h1 (actionX ∘ agential e) ∧
    Alternatives (agential e) t3 h1 actionX ∧
    ¬(∀ h (p : Path 5 Cell → Prop),
      Necessary (past t3 ∘ physical) h (p ∘ agential e) →
      Necessary (past t3 ∘ agential e) h (p ∘ agential e)) := by
  refine ⟨physical_determinism, ?_, action_possible e, ?_⟩
  · intro h same
    have eq := physical_determinism t3 h h1 same
    change actionX (cell e ∘ physical h)
    rw [eq]
    rfl
  · intro transfer
    exact (transfer_iff_no_split (cell e) physical physical_determinism t3).mp transfer
      (split_of_alternatives (action_possible e))

end Philosophy.Agency.List
end
