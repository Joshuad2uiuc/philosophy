module

import Philosophy.Logic.Studies.Ontology

namespace Tests.StudyOntology
open Philosophy.Logic.Studies.Ontology

/-- The two models preserve the observations as well as the proposed
analysis of predication. A second shade defeats uniqueness. -/
example :
    (Represented (Colors.scene true) ∧ ¬Unique (Colors.scene true)) ∧
    (Represented (Colors.scene false) ∧ ∃ a, Shared (Colors.scene false) a) := by
  refine ⟨⟨Colors.represented true,?_⟩,Colors.represented false,?_⟩
  · intro unique
    have e := unique (.shade false) (.shade true) (.inl rfl) (.inr rfl)
    exact Bool.noConfusion (Colors.Entity.shade.inj e)
  exact Colors.one_attribute.2 _ ⟨Colors.represented false,by simp [Unique,Colors.scene]⟩

open Quantifiers

/-- The unrestricted stock of numerals suffices even for other properties.
Adding a second name for every number does no harm. -/
example (property : Nat → Prop) :
    Objectual property ↔ Substitutional (fun t : Bool × Nat => property t.2) :=
  (coverage_iff (fun t : Bool × Nat => t.2)).mpr
    (fun x => ⟨(false,x),rfl⟩) property _ (fun _ => Iff.rfl)

/-- Agreement with the even numerals on a property such as being zero
cannot be generalized to all properties. -/
example :
    Substitutional (fun t : Nat => 2*t = 0) ∧
    ¬ (∀ property : Nat → Prop,
       Objectual property ↔ Substitutional (fun t : Nat => property (2*t))) :=
  ⟨⟨0,rfl⟩,fun all => missing_seven.2.1 ((all between).mp missing_seven.1)⟩

end Tests.StudyOntology
