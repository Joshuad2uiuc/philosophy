module

import Philosophy.Logic.Studies.Knowledge
import Philosophy.Logic.Studies.Modal
import Philosophy.Arguments.Gettier.Reconstruction
import Philosophy.Arguments.Knowability.Reconstruction

/-!
# Reading a box

Read `box r p x` as "every world accessible from x by r satisfies p".
Each example uses only the four public modules imported above.
-/

namespace RelationalTests

open Philosophy.Logic.Studies Philosophy.Arguments

-- A proof written for Gettier can be used with Fitch's argument order.
example {W : Type} {r : W → W → Prop} {p q : W → Prop} {x : W}
    (hp : Knowability.Reconstruction.box r p x) (step : ∀ y, p y → q y) :
    Knowability.Reconstruction.box r q x :=
  Gettier.Reconstruction.box_mono (r := r) (w := x) (p := p) (q := q) hp step

-- One world, no outgoing edge. Necessity is vacuous and possibility has no witness.
example : Modal.box (fun _ _ : Unit => False) (fun _ => False) () ∧
    ¬ Modal.dia (fun _ _ : Unit => False) (fun _ => True) () :=
  ⟨fun _ edge => edge, fun ⟨_, edge, _⟩ => edge⟩

-- Add one edge to that same world. Both judgments reverse.
example : ¬ Knowledge.box (fun _ _ : Unit => True) (fun _ => False) () ∧
    Knowability.Reconstruction.dia (fun _ _ : Unit => True) (fun _ => True) () :=
  ⟨fun h => h () True.intro, ⟨(), True.intro, True.intro⟩⟩

end RelationalTests
