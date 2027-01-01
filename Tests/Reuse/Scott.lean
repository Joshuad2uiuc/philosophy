module

import Philosophy.Arguments.Ontological.ScottKB
import Philosophy.Arguments.Existence.Readings

/-!
# Five statements shared by the Gödel–Scott and Kant studies

Each target uses the vocabulary of the existence study. The proof comes from
ScottKB. Neither the targets nor the imported proofs assume the axioms globally.
-/

namespace Reuse.Scott
open Philosophy.Arguments Ontological.ScottKB.Original Existence.Reconstruction

variable {W I : Type} {R : Access W} {P : Positive W I}

-- t1
example (a : A1a P) (b : A2 R P) (p : Property W I) (w : W) (h : P p w) :
    dia R (ex p) w :=
  Ontological.ScottKB.positive_possible a b p w h

-- point_essence
example (r : Access W) (x : I) (w : W) : ess r (point x w) x w :=
  Ontological.ScottKB.point_essence r x w

-- ne_iff
example (r : Access W) (x : I) (w : W) : NE r x w ↔ ∀ v, r w v → w = v :=
  Ontological.ScottKB.ne_iff r x w

-- diagonal
example (a : A1a P) (b : A2 R P) (c : A5 R P) (sym : B R) : Diagonal R :=
  Ontological.ScottKB.diagonal a b c sym

-- Exchange.essence
example (a : A1b P) (b : A4 R P) {x : I} {w : W} (h : G P x w) :
    ess R (G P) x w :=
  Ontological.ScottKB.godlike_essence a b h

-- Removing actual possession changes what counts as an essence.
example (r : Access W) (x : I) (w : W) : ess0 r empty x w ∧ ¬ ess r empty x w :=
  ⟨empty_essence x w, scott_rejects_empty x w⟩

end Reuse.Scott
