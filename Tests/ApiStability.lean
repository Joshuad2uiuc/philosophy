module

import Philosophy

/-!
# Selected public contracts

Inspired by MathEconLib's ApiStability.lean by Daniel Lyng, Bo Cowgill and Ruiz Chen.
These examples are independent specifications for Philosophy. A failure needs a design
review before changing the specification. See Docs/Reviewing.md.
Named private theorems survive compilation for replay without entering the library.
-/

namespace ApiStability

open Philosophy Philosophy.Logic Philosophy.Logic.Studies Philosophy.Arguments

section Modalities
variable {W : Type} (r : W → W → Prop) (p : W → Prop) (x : W)

-- Keep the quantifiers explicit so a simultaneous change to every wrapper still fails.
private theorem box_clause : Relational.box r p x ↔ ∀ y, r x y → p y := Iff.rfl
private theorem diamond_clause : Relational.dia r p x ↔ ∃ y, r x y ∧ p y := Iff.rfl
private theorem modal_box : Modal.box r p x ↔ Relational.box r p x := Iff.rfl
private theorem knowledge_box : Knowledge.box r p x ↔ Relational.box r p x := Iff.rfl
private theorem gettier_box : Gettier.Reconstruction.Box r x p ↔ Relational.box r p x := Iff.rfl
private theorem fitch_box : Knowability.Reconstruction.box r p x ↔ Relational.box r p x := Iff.rfl
private theorem modal_diamond : Modal.dia r p x ↔ Relational.dia r p x := Iff.rfl
private theorem fitch_diamond : Knowability.Reconstruction.dia r p x ↔ Relational.dia r p x := Iff.rfl

private theorem reflexivity : (∀ p x, Modal.box r p x → p x) ↔ ∀ x, r x x := Modal.t_iff r

end Modalities

-- Catalog/arguments/knowability/results/original-collapse.json
open Knowability.Reconstruction in
private theorem fitch_collapse {W : Type} {d : Relation W} {k : Operator W} {x : W} :
    AtTargets d k x → KP d k x → ∀ p, p x → k p x :=
  collapse

-- Catalog/arguments/gettier/results/contrast-access-compare.json
open Gettier.Reconstruction in
private theorem gettier_access {W O : Type} {p : Claim W} {m : Evidence W O} {w : W} {d : Route W O p} :
    Verdict m w d →
      Access.Knowledge m (Access.narrow m) w d ∧ ¬ Access.Knowledge m m.Same w d :=
  Access.compare

section Context
open Philosophy.Foundation FFL.Semantics
variable {F M : Type*} [FFL.Semantics M F] {c : Context F} {a goal : F}

private theorem premise_roles : c.premises = c.shared ∪ c.localPremises := rfl

private theorem support_requires_a_model : Context.Support M c goal ↔
    Satisfiable M c.premises ∧ Consequence M c.premises goal :=
  ⟨fun h => ⟨h.possible, h.follows⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem discharge : Satisfiable M c.premises → Consequence M c.premises a →
    Consequence M (insert a c.premises) goal → Context.Support M c goal :=
  Context.support_of_discharge

end Context

section Reuse
variable {X A B : Type} (view : X → A) (value : X → B)

-- An unobserved input still needs an answer for a total decoder.
private theorem recovery_total :
    Observation.Recovers view value ↔ ∃ f : A → B, ∀ x, f (view x) = value x :=
  Iff.rfl

private theorem recovery_empty_types :
    Observation.Recovers view value ↔
      (∀ ⦃x y⦄, view x = view y → value x = value y) ∧ Nonempty (A → B) :=
  Observation.recovers_iff_function view value

private theorem admissible_cases (allowed claim : X → Prop) :
    (∃ q : A → Prop, ∀ x : Subtype allowed, claim x.val ↔ q (view x.val)) ↔
      ∀ x y, allowed x → allowed y → view x = view y → (claim x ↔ claim y) :=
  Observation.descends_on_iff view allowed claim

-- Possession of the property at the present world is a separate conjunct.
private theorem scott_essence {W I : Type} (r : W → W → Prop)
    (p : I → W → Prop) (x : I) (w : W) :
    Scott.ess r p x w ↔ p x w ∧
      ∀ q : I → W → Prop, q x w → ∀ v, r w v → ∀ y, p y v → q y v :=
  Iff.rfl

variable {r : X → X → Prop} {x y : X}

private theorem zero_steps_allowed :
    Naming.Reconstruction.Path r x y ↔ Relation.ReflTransGen r x y :=
  Naming.Reconstruction.Path.iff_refl_trans_gen

private theorem step_required :
    Preemption.Reconstruction.Chain r x y ↔ Relation.TransGen r x y :=
  Preemption.Reconstruction.Chain.iff_trans_gen

private theorem reversal_allowed :
    Analyticity.Reconstruction.Path r x y ↔ Relation.EqvGen r x y :=
  Analyticity.Reconstruction.Path.iff_eqv_gen

end Reuse
end ApiStability
