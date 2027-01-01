module

import Philosophy

/-!
# Selected public contracts

Inspired by MathEconLib's ApiStability.lean by Daniel Lyng, Bo Cowgill and Ruiz Chen.
These examples are independent specifications for Philosophy. A failure needs a design
review before changing the specification. See Docs/Reviewing.md.
-/

namespace ApiStability

open Philosophy Philosophy.Logic Philosophy.Logic.Studies Philosophy.Arguments

section Modalities
variable {W : Type} (r : W → W → Prop) (p : W → Prop) (x : W)

-- Keep the quantifiers explicit so a simultaneous change to every wrapper still fails.
example : Relational.box r p x ↔ ∀ y, r x y → p y := Iff.rfl
example : Relational.dia r p x ↔ ∃ y, r x y ∧ p y := Iff.rfl
example : Modal.box r p x ↔ Relational.box r p x := Iff.rfl
example : Knowledge.box r p x ↔ Relational.box r p x := Iff.rfl
example : Gettier.Reconstruction.Box r x p ↔ Relational.box r p x := Iff.rfl
example : Knowability.Reconstruction.box r p x ↔ Relational.box r p x := Iff.rfl
example : Modal.dia r p x ↔ Relational.dia r p x := Iff.rfl
example : Knowability.Reconstruction.dia r p x ↔ Relational.dia r p x := Iff.rfl

example : (∀ p x, Modal.box r p x → p x) ↔ ∀ x, r x x := Modal.t_iff r

end Modalities

-- Catalog/arguments/knowability/results/original-collapse.json
open Knowability.Reconstruction in
example {W : Type} {d : Relation W} {k : Operator W} {x : W} :
    AtTargets d k x → KP d k x → ∀ p, p x → k p x :=
  collapse

-- Catalog/arguments/gettier/results/contrast-access-compare.json
open Gettier.Reconstruction in
example {W O : Type} {p : Claim W} {m : Evidence W O} {w : W} {d : Route W O p} :
    Verdict m w d →
      Access.Knowledge m (Access.narrow m) w d ∧ ¬ Access.Knowledge m m.Same w d :=
  Access.compare

section Context
open Philosophy.Foundation FFL.Semantics
variable {F M : Type*} [FFL.Semantics M F] {c : Context F} {a goal : F}

example : c.premises = c.shared ∪ c.localPremises := rfl

example : Context.Support M c goal ↔
    Satisfiable M c.premises ∧ Consequence M c.premises goal :=
  ⟨fun h => ⟨h.possible, h.follows⟩, fun h => ⟨h.1, h.2⟩⟩

example : Satisfiable M c.premises → Consequence M c.premises a →
    Consequence M (insert a c.premises) goal → Context.Support M c goal :=
  Context.support_of_discharge

end Context
end ApiStability
