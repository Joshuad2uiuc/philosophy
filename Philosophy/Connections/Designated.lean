module

public import Philosophy.Foundation.Context
public import Philosophy.Logic.Bilateral.Examples

/-!
# Designation as satisfaction

A point is a whole admissible assignment. Foundation needs only a test for
satisfaction of one formula at one point. Use positive support for this test.
This does not assume the stronger Tarskian clause for negation.

Gap exclusion can travel either with the model class or as shared premises.
The translation below preserves both possibility and consequence even when
the local premises change. It concerns the constant-free fragment.
-/

@[expose] public section
namespace Philosophy.Connections.Designated

open Philosophy.Foundation
open Philosophy.Logic.Bilateral

variable {α : Type*}

/-- The admission rule is a parameter. No choice is made for bare assignments. -/
structure Point (D : Evidence → Prop) (α : Type*) where
  assignment : α → Evidence
  allowed : Admissible D assignment

variable {D : Evidence → Prop} {Γ : Set (Formula α)} {a b : Formula α}

instance : FFL.Semantics (Point D α) (Formula α) :=
  ⟨fun w => Holds w.assignment⟩

def given (s : Set (Formula α)) : Premises α := fun p => p ∈ s

theorem models_iff (w : Point D α) :
    FFL.Semantics.ModelsSet w Γ ↔ Models D (given Γ) w.assignment :=
  ⟨fun h => ⟨w.allowed, fun _ ha => h.models_set ha⟩,
   fun h => ⟨fun {_} ha => h.holds _ ha⟩⟩

theorem possible_iff :
    FFL.Semantics.Satisfiable (Point D α) Γ ↔ Satisfiable D (given Γ) := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨_, (models_iff w).mp h⟩
  rintro ⟨v, h⟩
  exact ⟨⟨v, h.admissible⟩, (models_iff _).mpr h⟩

theorem consequence_iff :
    FFL.Semantics.Consequence (Point D α) Γ a ↔ Entails D (given Γ) a := by
  constructor
  · intro h v hv
    let w : Point D α := ⟨v, hv.admissible⟩
    exact FFL.Semantics.consequence_iff.mp h ((models_iff w).mpr hv)
  intro h
  apply FFL.Semantics.consequence_iff.mpr
  intro w hw
  exact h _ ((models_iff w).mp hw)

theorem support_iff {c : Context (Formula α)} :
    Context.Support (Point D α) c a ↔
      Satisfiable D (given c.premises) ∧ Entails D (given c.premises) a :=
  ⟨fun h => ⟨possible_iff.mp h.possible, consequence_iff.mp h.follows⟩,
   fun h => ⟨possible_iff.mpr h.1, consequence_iff.mpr h.2⟩⟩

/-- Supply all atomic instances of excluded middle once, as shared assumptions. -/
def complete (c : Context (Formula α)) : Context (Formula α) :=
  { c with shared := {p | withAtomicEM (given c.shared) p} }

theorem complete_premises (c : Context (Formula α)) :
    given (complete c).premises = withAtomicEM (given c.premises) := by
  funext p
  apply propext
  simp only [given, complete, withAtomicEM, Context.premises, Set.mem_union, Set.mem_ofPred_eq]
  exact or_assoc.trans ((or_congr Iff.rfl or_comm).trans or_assoc.symm)

theorem transfer (c : Context (Formula α)) (a : Formula α) :
    Context.Support (Point LP α) c a ↔ Context.Support (Point FDE α) (complete c) a := by
  rw [support_iff, support_iff, complete_premises]
  exact and_congr (exists_congr fun _ => models_lp_iff) lp_iff_fde_with_excluded_middle

theorem transfer_after_replacement (c : Context (Formula α)) (Γ : Set (Formula α))
    (a : Formula α) :
    Context.Support (Point LP α) (c.withLocals Γ) a ↔
    Context.Support (Point FDE α) ((complete c).withLocals Γ) a :=
  transfer (c.withLocals Γ) a

/-- A derived premise can be discharged even if the remaining premises
support a contradiction. Possibility stays explicit for each choice of D. -/
theorem discharge {c : Context (Formula α)}
    (possible : Satisfiable D (given c.premises))
    (grounds : Entails D (given c.premises) a)
    (step : Entails D (given (insert a c.premises)) b) :
    Context.Support (Point D α) c b :=
  Context.support_of_discharge (assumption := a) (possible_iff.mpr possible)
    (consequence_iff.mpr grounds) (consequence_iff.mpr step)

/-- Positive satisfaction of a negation need not be the absence of satisfaction. -/
theorem negation_overlap :
    ∃ w : Point LP Bool, FFL.Semantics.Models w Counterexample.p ∧
      FFL.Semantics.Models w Counterexample.p.neg ∧ ¬ FFL.Semantics.Models w Counterexample.q :=
  ⟨⟨Counterexample.assignment, Counterexample.admissible⟩, rfl, rfl,
    Counterexample.explosion.fails⟩

end Philosophy.Connections.Designated
end
