module

import Mathlib.Logic.Relator
import Philosophy.Arguments.DefiniteDescriptions.Reconstruction
import Philosophy.Arguments.Fission.Reconstruction
import Philosophy.Arguments.Mover.Reconstruction
import Philosophy.Arguments.Naming.Reconstruction
import Philosophy.Arguments.Ontological.ScottKB
import Philosophy.Arguments.RealDistinction.Comparison
import Philosophy.Arguments.SenseCertainty.Reconstruction
import Philosophy.Arguments.SkepticalTrilemma.Reconstruction
import Philosophy.Arguments.Underdetermination.Reconstruction

/-! # Uniqueness in each direction and the additional cost of existence -/

namespace Reuse.Uniqueness
open Philosophy.Arguments

variable {A B : Type} (r : A → B → Prop) (s : A → A → Prop)

example : Naming.Reconstruction.Single r ↔ Relator.RightUnique r := Iff.rfl
example : Mover.Reconstruction.once r ↔ Relator.RightUnique r := Iff.rfl
example : RealDistinction.Comparison.single r ↔ Relator.RightUnique r := Iff.rfl
example : SkepticalTrilemma.Reconstruction.single s ↔ Relator.RightUnique s := Iff.rfl
example : Ontological.ScottKB.Frames.functional s ↔ Relator.RightUnique s := Iff.rfl

-- Mathlib orders the conjuncts in the other direction.
example : Fission.Reconstruction.IdentityReading r ↔ Relator.BiUnique r :=
  (Fission.Reconstruction.identity_iff r).trans and_comm

-- A data set determines at most one theory. Witnesses for auxiliary settings
-- remain existential and can differ.
open Underdetermination.Reconstruction in
example {T C : Type} (m : Model T C A B) (tested : A → Prop) :
    Identifies m tested ↔ Relator.LeftUnique (fun t d => Fits m t tested d) := Iff.rfl

-- A single output can still have two inputs.
example : Naming.Reconstruction.Single (fun _ : Bool => fun _ : Unit => True) ∧
    ¬ Fission.Reconstruction.NoFusion (fun _ : Bool => fun _ : Unit => True) :=
  ⟨fun _ _ _ _ _ => rfl, fun h => Bool.false_ne_true (h false true () trivial trivial)⟩

open DefiniteDescriptions.Reconstruction

example (w : A) (x : B) :
    Naming.Reconstruction.sole r w x ↔ sole (r w) x := Iff.rfl

example (p : B → Prop) (x : B) : Fission.Reconstruction.lone p x ↔ sole p x := Iff.rfl

example (p q : B → Prop) (x : B) (h : SenseCertainty.Reconstruction.picks p x) :
    theF p q ↔ q x :=
  substitute h q

example (h : Naming.Reconstruction.Single r) (w : A) :
    unique (r w) ↔ ∃ x, r w x :=
  ⟨fun ⟨x, hx, _⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx, fun y hy => h w y x hy hx⟩⟩

-- Right uniqueness alone gives no witness.
example : Relator.RightUnique (fun _ _ : Unit => False) ∧ ¬ unique (fun _ : Unit => False) :=
  ⟨fun _ _ _ h => h.elim, fun ⟨_, h, _⟩ => h⟩

end Reuse.Uniqueness
