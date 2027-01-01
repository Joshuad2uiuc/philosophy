module

public import Philosophy.Logic.Relational

/-!
# Scott's clauses for quantified modal logic

The Gödel–Scott study and the comparison with Kant share these clauses. The
proofs come from `Ontological.ScottKB` and `Existence.Exchange`, following
the reconstruction of Scott by Benzmüller and Woltzenlogel Paleo.

The individual type is fixed across worlds. Quantification ranges over all
properties, including those that single out a world. Each theorem asks for
its own premises. In particular, symmetry (`B`) enters only in `diagonal`.
Local domains, restricted properties and the alternative without possession
have separate treatments in the studies.
-/

@[expose] public section
namespace Philosophy.Logic.Scott
open Relational

abbrev Access (W : Type) := W → W → Prop
abbrev Sentence (W : Type) := W → Prop
abbrev Property (W I : Type) := I → Sentence W
abbrev Positive (W I : Type) := Property W I → Sentence W

variable {W I : Type} {R : Access W} {P : Positive W I}

def valid (f : Sentence W) : Prop := ∀ w, f w
def ex (p : Property W I) : Sentence W := fun w => ∃ x, p x w
def neg (p : Property W I) : Property W I := fun x w => ¬ p x w
def entails (r : Access W) (p q : Property W I) : Sentence W :=
  box r (fun v => ∀ x, p x v → q x v)
def B (r : Access W) : Prop := ∀ w v, r w v → r v w

-- D1, D2 and D3. In D2 Scott requires actual possession.
def G (pos : Positive W I) : Property W I :=
  fun x w => ∀ p, pos p w → p x w
def ess (r : Access W) (p : Property W I) : Property W I :=
  fun x w => p x w ∧ ∀ q, q x w → entails r p q w
def NE (r : Access W) : Property W I :=
  fun x w => ∀ p, ess r p x w → box r (ex p) w

-- These propositions are global. In particular A2 is evaluated at the
-- world where the positivity premise holds, with necessity relative to it.
def A1a (pos : Positive W I) : Prop := ∀ p w, pos (neg p) w → ¬ pos p w
def A1b (pos : Positive W I) : Prop := ∀ p w, ¬ pos p w → pos (neg p) w
def A2 (r : Access W) (pos : Positive W I) : Prop :=
  ∀ p q w, pos p w → entails r p q w → pos q w
def A3 (pos : Positive W I) : Prop := valid (pos (G pos))
def A4 (r : Access W) (pos : Positive W I) : Prop :=
  ∀ p w, pos p w → box r (pos p) w
def A5 (r : Access W) (pos : Positive W I) : Prop := valid (pos (NE r))

/-- A1a and A2 suffice. No frame condition enters this possibility claim. -/
theorem positive_possible (a1a : A1a P) (a2 : A2 R P) (p : Property W I) (w : W)
    (hp : P p w) : dia R (ex p) w := by
  apply Classical.byContradiction
  intro impossible
  have entail : entails R p (neg p) w := by
    intro v edge y h
    exact fun _ => impossible ⟨v, edge, y, h⟩
  exact a1a p w (a2 p (neg p) w hp entail) hp

theorem positive_at (a : A1b P) {x : I} {w : W} (gx : G P x w)
    (q : Property W I) (holds : q x w) : P q w :=
  Classical.byContradiction fun no => gx _ (a q w no) holds

theorem godlike_essence (a1b : A1b P) (a4 : A4 R P) {x : I} {w : W} (gx : G P x w) :
    ess R (G P) x w := by
  refine ⟨gx, ?_⟩
  intro q qx v edge y gy
  exact gy q (a4 q w (positive_at a1b gx q qx) v edge)

/-- This property can distinguish both an individual and a world. -/
def point (x : I) (w : W) : Property W I := fun y v => x = y ∧ w = v

theorem point_essence (r : Access W) (x : I) (w : W) : ess r (point x w) x w := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro q qx v _ y atPoint
  obtain ⟨rfl, rfl⟩ := atPoint
  exact qx

/-- The forward implication uses the full property domain. A world with
no successors satisfies both sides. -/
theorem ne_iff (r : Access W) (x : I) (w : W) :
    NE r x w ↔ ∀ v, r w v → w = v := by
  constructor
  · intro ne v edge
    obtain ⟨_, h⟩ := ne (point x w) (point_essence r x w) v edge
    exact h.2
  · intro same p hp v edge
    cases same v edge
    exact ⟨x, hp.1⟩

def Diagonal (r : Access W) : Prop := ∀ w v, r w v ↔ w = v

/-- A5 and possibility supply a successor. Symmetry makes its source a
successor in turn. Necessary existence then forces the two worlds to agree. -/
theorem diagonal (a1a : A1a P) (a2 : A2 R P) (a5 : A5 R P) (sym : B R) :
    Diagonal R := by
  intro w v
  obtain ⟨u, edge, x, ne⟩ := positive_possible a1a a2 (NE R) w (a5 w)
  have same := (ne_iff R x u).mp ne
  have hw : u = w := same w (sym w u edge)
  subst u
  exact ⟨same v, fun h => h ▸ edge⟩

end Philosophy.Logic.Scott
end
