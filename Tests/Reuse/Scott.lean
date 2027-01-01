module

import Philosophy.Arguments.Ontological.ScottKB
import Philosophy.Arguments.Existence.Readings

/-!
# Five statements shared by the Gödel–Scott and Kant studies

The first five examples apply the ScottKB wrappers in the existence study’s
vocabulary. Both studies use Logic.Scott with explicit premises.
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

-- An independent statement of the possession clause and its quantifiers.
example (r : Access W) (p : Property W I) (x : I) (w : W) :
    Philosophy.Logic.Scott.ess r p x w ↔
      p x w ∧ ∀ q : I → W → Prop, q x w → ∀ v, r w v → ∀ y, p y v → q y v :=
  Iff.rfl

-- The frame test for NE is local. It does not force a successor.
example : NE (fun _ _ : Unit => False) () () ∧ ¬ Diagonal (fun _ _ : Unit => False) :=
  ⟨(Philosophy.Logic.Scott.ne_iff _ () ()).mpr (fun _ h => h.elim),
    fun d => (d () ()).mpr rfl⟩

-- With all the premises, the existence study can use Scott's inhabited
-- two-world model. Its diagonal frame does not imply one common bearer.
example : Diagonal (@Eq Bool) ∧
    ¬ ∃ x, ∀ w, G (Ontological.ScottKB.pointed (fun b : Bool => b)) x w := by
  obtain ⟨sc, sym, no⟩ := Ontological.ScottKB.two_world_model
  exact ⟨diagonal sc.a1a sc.a2 sc.a5 sym, no⟩

end Reuse.Scott
