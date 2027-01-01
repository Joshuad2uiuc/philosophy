module

public import Init

/-!
# Modalities over a relation

The caller chooses what an edge means. No condition on the relation is implicit.
The modal and epistemic studies and the Gettier and Fitch reconstructions use these
clauses through their existing public names.
-/

@[expose] public section
namespace Philosophy.Logic.Relational

universe u
variable {W : Type u}

/-- The claim holds at every accessible world, vacuously if there are none. -/
def box (r : W → W → Prop) (p : W → Prop) (x : W) : Prop :=
  ∀ y, r x y → p y

/-- An accessible world witnesses the claim. -/
def dia (r : W → W → Prop) (p : W → Prop) (x : W) : Prop :=
  ∃ y, r x y ∧ p y

/-- Pointwise entailment remains valid under the same accessibility relation. -/
theorem box_mono {r : W → W → Prop} {p q : W → Prop} {x : W}
    (hp : box r p x) (step : ∀ y, p y → q y) : box r q x :=
  fun y edge => step y (hp y edge)

end Philosophy.Logic.Relational
end
