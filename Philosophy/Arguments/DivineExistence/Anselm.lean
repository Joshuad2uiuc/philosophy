module

public import Std

/-!
# Anselm on actuality and the conceivability of absence

Proslogion II–IV, trans. Sidney Norton Deane
https://sourcebooks.web.fordham.edu/basis/anselm-proslogium.asp

An interpretive reconstruction. C ranges over intentional contents, I over
potential instances, S over scenarios a thinker can entertain. An instance
requires a positive realization claim. Neither naming nor imagining a content
provides one. Entertaining a scenario does not certify metaphysical possibility.
-/

@[expose] public section
namespace Philosophy.Arguments.DivineExistence.Anselm

structure Reading (C I S : Type) where
  understands : Prop
  conceivable : C → Prop
  greater : C → C → Prop
  actual : I → C → Prop
  imagines : S → Prop
  depicts : S → I → C → Prop
  counterpart : C → C → Prop

variable {C I S : Type} (m : Reading C I S)

def Realized (c : C) := ∃ i, m.actual i c
def CanPicture (c : C) := ∃ s, m.imagines s ∧ ∃ i, m.depicts s i c
def CanDeny (c : C) := ∃ s, m.imagines s ∧ ¬ ∃ i, m.depicts s i c

-- A maximal content need not exceed every rival or be unique.
def Maximal (c : C) :=
  m.conceivable c ∧ ∀ d, m.conceivable d → ¬m.greater d c

-- II. Understanding a phrase is weaker than grasping a maximal content.
def Grasp := m.understands → ∃ c, Maximal m c

-- The first comparison needs both an available counterpart and a ranking.
-- An imagined instance of d need not actually exist.
def Envision := ∀ c, m.conceivable c → ¬Realized m c →
  ∃ d, m.conceivable d ∧ m.counterpart d c ∧ CanPicture m d

def RealityRank := ∀ c d, m.conceivable c → ¬Realized m c →
  m.conceivable d → m.counterpart d c → CanPicture m d → m.greater d c

theorem realized_of_maximal (picture : Envision m) (rank : RealityRank m)
    {c : C} (top : Maximal m c) : Realized m c := by
  apply Classical.byContradiction
  intro missing
  obtain ⟨d, available, same, depicted⟩ := picture c top.1 missing
  exact top.2 d available (rank c d top.1 missing available same depicted)

-- III. The second comparison uses a distinct ranking. Requiring CanPicture
-- prevents failure of conceivability by an empty collection of scenarios.
def StableCandidate :=
  ∃ d, m.conceivable d ∧ CanPicture m d ∧ ¬CanDeny m d

def AbsenceRank := ∀ c d, m.conceivable c → CanDeny m c →
  m.conceivable d → CanPicture m d → ¬CanDeny m d → m.greater d c

theorem absence_inconceivable_of_maximal (candidate : StableCandidate m) (rank : AbsenceRank m)
    {c : C} (top : Maximal m c) : ¬CanDeny m c := by
  intro absent
  obtain ⟨d, available, pictured, stable⟩ := candidate
  exact top.2 d available (rank c d top.1 absent available pictured stable)

-- Both conclusions apply to the same content. Its individual witnesses
-- need not coincide across scenarios. No identifying predicate for God
-- or uniqueness principle is inferred.
theorem maximal_realized_and_absence_inconceivable (heard : m.understands) (grasp : Grasp m)
    (picture : Envision m) (realRank : RealityRank m)
    (candidate : StableCandidate m) (denyRank : AbsenceRank m) :
    ∃ c, Maximal m c ∧ Realized m c ∧ ¬CanDeny m c := by
  obtain ⟨c, top⟩ := grasp heard
  exact ⟨c, top, realized_of_maximal m picture realRank top,
    absence_inconceivable_of_maximal m candidate denyRank top⟩

-- Finite tests. The higher content is true. Its counterpart is false
-- and vice versa. Both are depicted in the scenario true. In the other
-- scenario the vulnerable content is absent. The actual interpretation
-- is independent of what the thinker entertains.
def exampleReading (missing vulnerable : Bool) : Reading Bool Bool Bool where
  understands := True
  conceivable := fun _ => True
  greater := fun d c => d = true ∧ c = false
  actual := fun i c => i = c ∧ c ≠ missing
  imagines := fun _ => True
  depicts := fun s i c => i = c ∧ (s = true ∨ c ≠ vulnerable)
  counterpart := fun d c => d ≠ c

-- The lower content activates both comparisons. The upper one passes both.
theorem joint_model :
    let r := exampleReading false false
    r.understands ∧ Grasp r ∧ Envision r ∧ RealityRank r ∧
    StableCandidate r ∧ AbsenceRank r ∧
    (Maximal r true ∧ Realized r true ∧ ¬CanDeny r true) ∧
    (r.conceivable false ∧ ¬Realized r false ∧ CanDeny r false) := by
  simp [Grasp, Envision, RealityRank, StableCandidate, AbsenceRank, Maximal,
    CanPicture, Realized, CanDeny, exampleReading, Bool.forall_bool, Bool.exists_bool]

-- Remove only the ranking premise of II. The maximal content can be
-- absent in reality even though this thinker cannot picture its absence.
theorem countermodel_without_reality_rank :
    let r := exampleReading true false
    r.understands ∧ Grasp r ∧ Envision r ∧ ¬RealityRank r ∧
    StableCandidate r ∧ AbsenceRank r ∧
    ¬ ∃ c, Maximal r c ∧ Realized r c := by
  simp [Grasp, Envision, RealityRank, StableCandidate, AbsenceRank, Maximal,
    CanPicture, Realized, CanDeny, exampleReading, Bool.forall_bool, Bool.exists_bool]

-- Remove only the ranking premise of III. Actuality survives but the
-- maximal content can be pictured as absent.
theorem countermodel_without_absence_rank :
    let r := exampleReading false true
    r.understands ∧ Grasp r ∧ Envision r ∧ RealityRank r ∧
    StableCandidate r ∧ ¬AbsenceRank r ∧
    Maximal r true ∧ Realized r true ∧ CanDeny r true := by
  simp [Grasp, Envision, RealityRank, StableCandidate, AbsenceRank, Maximal,
    CanPicture, Realized, CanDeny, exampleReading, Bool.forall_bool, Bool.exists_bool]

-- Remove only the bridge from verbal understanding to maximal content.
-- The natural numbers have a strict order and no greatest member. Zero
-- alone lacks an instance and is absent from the pictured scenario false.
def ascending : Reading Nat Nat Bool where
  understands := True
  conceivable := fun _ => True
  greater := fun d c => c < d
  actual := fun i c => i = c ∧ c ≠ 0
  imagines := fun _ => True
  depicts := fun s i c => i = c ∧ (s = true ∨ c ≠ 0)
  counterpart := fun d c => d = c + 1

theorem countermodel_without_grasp :
    ascending.understands ∧ ¬Grasp ascending ∧
    Envision ascending ∧ RealityRank ascending ∧
    StableCandidate ascending ∧ AbsenceRank ascending ∧
    ¬ ∃ c, Maximal ascending c := by
  have none : ¬ ∃ c, Maximal ascending c := by
    rintro ⟨c, top⟩
    exact top.2 (c + 1) trivial (Nat.lt_succ_self c)
  refine ⟨trivial, fun grasp => none (grasp trivial), ?_, ?_, ?_, ?_, none⟩
  · intro c _ _
    exact ⟨c + 1, trivial, rfl, true, trivial, c + 1, rfl, Or.inl rfl⟩
  · intro c d _ _ _ same _
    change d = c + 1 at same
    subst d
    exact Nat.lt_succ_self c
  · exact ⟨1, trivial, ⟨true, trivial, 1, rfl, Or.inl rfl⟩,
      fun ⟨_, _, h⟩ => h ⟨1, rfl, Or.inr (by decide)⟩⟩
  · rintro c d _ ⟨_, _, absent⟩ _ _ stable
    have hc : c = 0 := Classical.byContradiction fun h => absent ⟨c, rfl, Or.inr h⟩
    have hd : d ≠ 0 := by
      intro hd
      apply stable
      refine ⟨false, trivial, ?_⟩
      rintro ⟨_, _, h | h⟩
      · contradiction
      · exact h hd
    exact hc.symm ▸ Nat.pos_of_ne_zero hd

end Philosophy.Arguments.DivineExistence.Anselm
