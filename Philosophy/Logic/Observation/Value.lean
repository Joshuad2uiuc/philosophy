module

public import Mathlib.Logic.Function.Basic
public import Philosophy.Logic.Observation.Basic

/-!
# Recovering values from observations

Twin Earth, Fission and the Bulgakov critique ask when one total decoder
works. Mathlib's `Function.FactorsThrough` tests agreement on observed
inputs. Its `extend_apply` constructs the required extension given a rule
for unused inputs. The forward implication needs no choice or fallback.
-/

@[expose] public section
namespace Philosophy.Logic.Observation

universe u v w
variable {X : Type u} {A : Type v} {B : Type w}

theorem Recovers.factorsThrough {view : X → A} {value : X → B}
    (h : Recovers view value) : Function.FactorsThrough value view := by
  obtain ⟨f, hf⟩ := h
  exact fun x y e => (hf x).symm.trans ((congrArg f e).trans (hf y))

/-- Exact even for empty types. A function out of an empty observation
type exists even if there is no value to use as a constant fallback. -/
theorem recovers_iff_function (view : X → A) (value : X → B) :
    Recovers view value ↔ Function.FactorsThrough value view ∧ Nonempty (A → B) := by
  constructor
  · exact fun h => ⟨h.factorsThrough, h.elim fun f _ => ⟨f⟩⟩
  · rintro ⟨h, ⟨fallback⟩⟩
    exact ⟨_, h.extend_apply fallback⟩

/-- A single default value suffices to fill any gaps. -/
theorem recovers_iff (view : X → A) (value : X → B) (fallback : B) :
    Recovers view value ↔ Function.FactorsThrough value view :=
  (recovers_iff_function view value).trans
    ⟨And.left, fun h => ⟨h, ⟨fun _ => fallback⟩⟩⟩

/-- Restricting the reports to realized observations removes the need for
a fallback, including when there are no reports at all. -/
theorem recovers_iff_of_surjective (view : X → A) (value : X → B)
    (all : Function.Surjective view) :
    Recovers view value ↔ Function.FactorsThrough value view :=
  ⟨Recovers.factorsThrough, fun h =>
    ⟨fun a => value (all a).choose, fun x => h (all (view x)).choose_spec⟩⟩

end Philosophy.Logic.Observation
end
