module

import Philosophy.Arguments.Covenants.Reconstruction
import Philosophy.Arguments.FunctionArgument.Reconstruction
import Philosophy.Arguments.Implicature.Reconstruction
import Philosophy.Arguments.Integrity.Reconstruction
import Philosophy.Arguments.ParetianLiberal.Reconstruction
import Philosophy.Arguments.RingOfGyges.Reconstruction
import Philosophy.Arguments.Wager.Reconstruction

/-! # Maximal elements depend on the feasible set and orientation of the comparison -/

namespace Reuse.Choice
open Philosophy.Arguments

variable {X : Type} (better : X → X → Prop) (x : X)

example (menu : List X) :
    FunctionArgument.Reconstruction.Best better (· ∈ menu) x ↔
      ParetianLiberal.Reconstruction.Maximal better menu x := Iff.rfl

example : FunctionArgument.Reconstruction.Best better (fun _ => True) x ↔
    RingOfGyges.Reconstruction.Best better x :=
  ⟨fun h y => h.2 y trivial, fun h => ⟨trivial, fun y _ => h y⟩⟩

-- The answer with the larger payoff is preferred.
open Covenants.Reconstruction in
example (m : Motive) (r : Second) :
    Rational m r ↔ RingOfGyges.Reconstruction.Best (fun s t => replyScore m t < replyScore m s) r :=
  ⟨fun h s => Nat.not_lt.mpr (h s), fun h s => Nat.le_of_not_gt (h s)⟩

-- Here the comparison goes the other way. A smaller loss is preferred.
open Integrity.Reconstruction in
example {n : Nat} (p : Plan) (extra : Fin n → Nat) (a : Decision (Fin n)) :
    Optimal p extra a ↔ RingOfGyges.Reconstruction.Best (fun b c => loss p extra b < loss p extra c) a :=
  ⟨fun h b => Nat.not_lt.mpr (h b), fun h b => Nat.le_of_not_gt (h b)⟩

-- A locally maximal option can have a better alternative outside the menu.
example : ParetianLiberal.Reconstruction.Maximal (· > ·) [0] (0 : Nat) ∧
    ¬ RingOfGyges.Reconstruction.Best (· > ·) (0 : Nat) := by
  constructor
  · exact ⟨by simp, fun y hy => by simp at hy; simp [hy]⟩
  · exact fun h => h 1 (by decide)

-- A supported answer is maximal among live, supported alternatives when
-- the answer itself belongs to the menu. The reverse direction is classical.
open Implicature.Reconstruction in
example (a : Menu X) (p e : Claim X) (live : a p) :
    Answer a p e ↔
      FunctionArgument.Reconstruction.Best stronger (fun q => a q ∧ K e q) p := by
  constructor
  · exact fun h => ⟨⟨live, h.1⟩, fun q hq s => primary h hq.1 s hq.2⟩
  · exact fun h => ⟨h.1.2, fun q hq k step =>
      Classical.byContradiction fun no => h.2 q ⟨hq, k⟩ ⟨step, no⟩⟩

-- The empty menu excludes the statement as a candidate but supplies no rival.
open Implicature.Reconstruction in
example : Answer (fun _ => False) (fun _ : Unit => True) (fun _ => True) ∧
    ¬ FunctionArgument.Reconstruction.Best stronger (fun _ => False) (fun _ : Unit => True) :=
  ⟨⟨fun _ h => h, fun _ h => h.elim⟩, fun h => h.1⟩

-- A greatest expected utility gives a maximal option. With an undefined
-- value even a singleton can have a maximal option but no greatest one.
open Wager.Reconstruction in
example {R : Type} [LE R] (menu : X → Prop) (v : X → Value R) (h : MaxEU menu v x) :
    FunctionArgument.Reconstruction.Best
      (fun a b => atLeast (v a) (v b) ∧ ¬ atLeast (v b) (v a)) menu x :=
  ⟨h.1, fun y hy e => e.2 (h.2 y hy)⟩

open Wager.Reconstruction in
example : let v : Unit → Value Nat := fun _ => .undefined
    RingOfGyges.Reconstruction.Best
      (fun a b => atLeast (v a) (v b) ∧ ¬ atLeast (v b) (v a)) () ∧
    ¬ ∃ a, MaxEU (fun _ => True) v a :=
  ⟨fun _ h => h.2 h.1, undefined_blocks_max (bad := ()) trivial rfl⟩

end Reuse.Choice
