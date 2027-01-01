module

import Philosophy.Arguments.AlternativePossibilities.Reconstruction
import Philosophy.Arguments.Cogito.Language
import Philosophy.Arguments.Conceivability.Comparison
import Philosophy.Arguments.Existence.Reconstruction
import Philosophy.Arguments.HappinessOfFish.Reconstruction
import Philosophy.Arguments.Inscrutability.Readings
import Philosophy.Arguments.IsOught.Comparison
import Philosophy.Arguments.Ontological.ScottKB
import Philosophy.Arguments.Recognition.Reconstruction
import Philosophy.Arguments.SeaBattle.Reconstruction
import Philosophy.Logic.Relational

/-! # Reuse the relational clauses while keeping the choice of relation visible -/

namespace Reuse.Modalities
open Philosophy.Arguments Philosophy.Logic.Relational

variable {W H : Type} (r : W → W → Prop) (p : W → Prop) (w : W)

example : Cogito.Inquiry.necessarily r p = box r p := rfl
example : Cogito.Inquiry.possibly r p = dia r p := rfl
example : Conceivability.Comparison.must r p = box r p := rfl
example : Conceivability.Comparison.may r p = dia r p := rfl
example : Existence.Reconstruction.box r p = box r p := rfl
example : Existence.Reconstruction.dia r p = dia r p := rfl
example : Ontological.ScottKB.box r p = box r p := rfl
example : Ontological.ScottKB.dia r p = dia r p := rfl

open Recognition.Reconstruction in
example {A : Type} (visible : Prop) (i : A) (s : Encounter A) (q : Encounter A → Prop) :
    knows visible i s q ↔ box (sameView visible i) q s := Iff.rfl

open SeaBattle.Reconstruction in
example (s : Record W H) (t : Nat) (event : Event W) (b : Bool) :
    Settled s t w event b ↔ box (Together s t) (fun v => event v = b) w := Iff.rfl

-- A use outside modal vocabulary. The shared operation carries no interpretation of r.
example (q : W → Prop) (h : Inscrutability.Exchange.color r p w) (step : ∀ v, p v → q v) :
    Inscrutability.Exchange.color r q w :=
  box_mono (r := r) (p := p) (q := q) (x := w) h step

-- Agreement on an observation imposes reflexivity. An arbitrary relation need not.
example (obs : W → H) : HappinessOfFish.Reconstruction.K obs p w ↔
    box (fun x y => obs y = obs x) p w := Iff.rfl

example (obs : W → H) (h : HappinessOfFish.Reconstruction.K obs p w) : p w :=
  h w rfl

example : box (fun _ _ : Unit => False) (fun _ => False) () ∧
    ¬ dia (fun _ _ : Unit => False) (fun _ => True) () :=
  ⟨fun _ edge => edge, fun ⟨_, edge, _⟩ => edge⟩

open IsOught.Comparison

example (obs : W → H) :
    sees .guarantee obs p w ↔ HappinessOfFish.Reconstruction.K obs p w := Iff.rfl

-- The deliberative reading additionally requires a case where the claim fails.
example : sees .guarantee id (fun _ => True) () ∧ ¬ sees .deliberative id (fun _ => True) () :=
  ⟨fun _ _ => trivial, fun ⟨_, _, h⟩ => h trivial⟩

-- The prediction test ranges over exactly the histories with the same cue.
open AlternativePossibilities.Reconstruction in
example {A N S : Type} (g : Setting A N S) (h : History A N) :
    g.PredictsHere h ↔ HappinessOfFish.Reconstruction.K g.cue (fun k => g.inclination k = true) h :=
  Iff.rfl

end Reuse.Modalities
