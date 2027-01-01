module

public import Foundation.Logic.Semantics

/-!
# Contexts with shared and local assumptions

For semantics based on sets of premises, choosing which claims travel between
contexts is a separate decision from proving the current consequence.
-/

@[expose] public section
namespace Philosophy.Foundation

/-- The distinction belongs to a reading. The same formula may be local in another reading. -/
structure Context (F : Type*) where
  shared : Set F
  localPremises : Set F

namespace Context

variable {F : Type*}

/-- All premises available in this context. -/
def premises (c : Context F) : Set F := c.shared ∪ c.localPremises

/-- Carry only shared commitments to a new set of local premises. -/
def withLocals (c : Context F) (next : Set F) : Context F := { c with localPremises := next }

variable {M : Type*} [FFL.Semantics M F]

/-- A result with evidence that its premises can hold together. -/
structure Support (M : Type*) [FFL.Semantics M F] (c : Context F) (goal : F) : Prop where
  possible : FFL.Semantics.Satisfiable M c.premises
  follows : FFL.Semantics.Consequence M c.premises goal

/-- An explicit countermodel refutes a consequence, independently of proof search. -/
theorem not_consequence_of_countermodel {c : Context F} {goal : F} (w : M)
    (premises_hold : FFL.Semantics.ModelsSet w c.premises)
    (fails : ¬ FFL.Semantics.Models w goal) :
    ¬ FFL.Semantics.Consequence M c.premises goal :=
  fun consequence => fails (FFL.Semantics.consequence_iff.mp consequence premises_hold)

/-- A separate derivation can discharge a hypothesis under the same interpretation.
The caller must supply a witness of possibility for the remaining context. -/
theorem support_of_discharge {c : Context F} {assumption goal : F}
    (possible : FFL.Semantics.Satisfiable M c.premises)
    (grounds : FFL.Semantics.Consequence M c.premises assumption)
    (step : FFL.Semantics.Consequence M (insert assumption c.premises) goal) :
    Support M c goal := by
  refine ⟨possible, FFL.Semantics.consequence_iff.mpr ?_⟩
  intro w hw
  apply FFL.Semantics.consequence_iff.mp step (𝓜 := w)
  constructor
  intro f member
  rcases Set.mem_insert_iff.mp member with rfl | fromContext
  · exact FFL.Semantics.consequence_iff.mp grounds hw
  · exact hw.models_set fromContext

end Context
end Philosophy.Foundation
end
