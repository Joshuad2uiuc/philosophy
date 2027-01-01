module

public import Std

/-!
# Propositional counterparts of four reconstructions

Conditional reconstructions only. The propositional letters stand for
whole claims. No premise about greatness, reality or time is a Lean axiom. -/

@[expose] public section
namespace Philosophy.Arguments.DivineExistence.Lineage

-- Proslogion II and III. Greater abbreviates the conceivability of a
-- greater candidate. Denial means conceivability of the candidate's absence.
theorem reality_of_comparison {real greater : Prop} (limit : ¬ greater)
    (comparison : ¬real → greater) : real :=
  Classical.byContradiction fun h => limit (comparison h)

theorem denial_excluded_of_rank {denial greater : Prop} (limit : ¬ greater)
    (rank : denial → greater) : ¬ denial :=
  fun h => limit (rank h)

theorem reality_and_no_denial {real greater denial : Prop} (limit : ¬ greater)
    (comparison : ¬real → greater) (rank : denial → greater) :
    real ∧ ¬denial :=
  ⟨reality_of_comparison limit comparison, denial_excluded_of_rank limit rank⟩

-- What if an understood description alone does not license comparison?
theorem understanding_without_reality :
    ∃ understood greater real : Prop, understood ∧ ¬greater ∧ ¬real :=
  ⟨True, False, False, trivial, id, id⟩

-- Fifth Meditation. A schematic rule for moving from a clear perception
-- of inclusion in a true nature to an affirmative judgment.
theorem existence_included {allPerfections existencePerfect included : Prop}
    (all : allPerfections) (perfect : existencePerfect)
    (rule : allPerfections → existencePerfect → included) : included :=
  rule all perfect

theorem judgment_from_inclusion {allPerfections existencePerfect included existsGod : Prop}
    (all : allPerfections) (perfect : existencePerfect)
    (rule : allPerfections → existencePerfect → included)
    (judgment : included → existsGod) : existsGod :=
  judgment (existence_included all perfect rule)

theorem inclusion_without_instance :
    ∃ G E : Unit → Prop, (∀ x, G x → E x) ∧ ¬ ∃ x, G x := by
  exact ⟨fun _ => False, fun _ => True, fun _ _ => trivial, fun ⟨_, h⟩ => h⟩

-- A conflict, if genuine, would be either immediate or demonstrable.
theorem conflict_excluded {conflict immediate demonstrable : Prop}
    (analysis : conflict → immediate ∨ demonstrable)
    (distinct : ¬immediate) (simple : ¬demonstrable) : ¬conflict :=
  fun c => (analysis c).elim distinct simple

theorem actuality_from_compatibility {conflict immediate demonstrable possible actual : Prop}
    (analysis : conflict → immediate ∨ demonstrable)
    (distinct : ¬immediate) (simple : ¬demonstrable)
    (joint : ¬conflict → possible) (existence : possible → actual) : actual :=
  existence (joint (conflict_excluded analysis distinct simple))

-- Three constraints on two Boolean coordinates. These test the general inference
-- from pairwise satisfaction to a common witness.
theorem pairwise_without_joint_witness :
    ∃ A B C : Bool × Bool → Prop,
      (∃ x, A x ∧ B x) ∧ (∃ x, A x ∧ C x) ∧ (∃ x, B x ∧ C x) ∧
      ¬ ∃ x, A x ∧ B x ∧ C x := by
  refine ⟨fun x => x.1 = true, fun x => x.2 = true, fun x => x.1 ≠ x.2,
    ⟨(true, true), rfl, rfl⟩, ⟨(true, false), rfl, by decide⟩,
    ⟨(false, true), rfl, by decide⟩, ?_⟩
  rintro ⟨x, h, k, ne⟩
  exact ne (h.trans k.symm)

-- First proposition of the first treatise. The rejection of an endless
-- past is a premise. No claim about a physical cosmology is checked here.
theorem beginning_of_regress_excluded {began endless : Prop} (regress : ¬began → endless)
    (finitePast : ¬endless) : began :=
  Classical.byContradiction fun h => finitePast (regress h)

theorem causation_from_beginning {began endless caused : Prop} (regress : ¬began → endless)
    (finitePast : ¬endless) (cause : began → caused) : caused :=
  cause (beginning_of_regress_excluded regress finitePast)

theorem unexcluded_regress_without_cause :
    ∃ began endless caused : Prop,
      (¬began → endless) ∧ (began → caused) ∧ ¬caused :=
  ⟨False, True, False, fun _ => trivial, id, id⟩

end Philosophy.Arguments.DivineExistence.Lineage
