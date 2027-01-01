module

import Philosophy.Arguments.Counterparts.Reconstruction
import Philosophy.Arguments.Incommensurability.Reconstruction
import Philosophy.Arguments.Indiscernibles.Reconstruction
import Philosophy.Arguments.Mary.Reconstruction
import Philosophy.Arguments.MasterArgument.Reconstruction
import Philosophy.Arguments.SubstanceMonism.Reconstruction

/-! # What information is included in a profile? -/

namespace Reuse.Profiles
open Philosophy.Arguments

variable {X W A : Type}

-- The intrinsic trait test compares only worlds in which the individual occurs.
open Counterparts.Reconstruction in
example (s : Scene W X) :
    Intrinsic s ↔ ∀ x i, Mary.Reconstruction.FixedByPhysics (fun _ : W => ())
      (fun w => s.atWorld w x) (fun w => s.has w x i) := by
  rw [compatibility]
  exact ⟨fun h x i u v hu hv _ => h u v x i hu hv, fun h u v x i hu hv => h x i u v hu hv rfl⟩

-- Identity given equality of all attributes is injectivity on the local domain.
open SubstanceMonism.Reconstruction in
example (m : Account W X A) :
    ProfileIdentity m ↔ ∀ w, Function.Injective (fun x : Subtype (m.sub w) => m.has x.val) :=
  ⟨fun h w x y e => Subtype.ext (h w x y x.property y.property (fun a => iff_of_eq (congrFun e a))),
    fun h w x y hx hy e => congrArg Subtype.val
      (h w (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (funext fun a => propext (e a)))⟩

open Indiscernibles.Reconstruction

-- A full profile here includes both argument positions of every binary relation.
private def profile (m : Model X) (x : X) :=
  (fun i => m.mono i x, fun i => m.pair i x, fun i y => m.pair i y x)

example (m : Model X) (x y : X) : ProfileSame m x y ↔ profile m x = profile m y := by
  simp only [profile, Prod.mk.injEq, funext_iff, eq_iff_iff, ProfileSame]

private def markedPair : Model Bool where
  mono _ _ := True
  pair _ x _ := x = true

example : (∀ i, markedPair.mono i true ↔ markedPair.mono i false) ∧
    ¬ ProfileSame markedPair true false :=
  ⟨fun _ => Iff.rfl, fun h => Bool.false_ne_true ((h.2.1 0 false).mp rfl)⟩

-- Feature-by-feature agreement transfers an entire positive sketch.
open Incommensurability.Reconstruction MasterArgument.Reconstruction in
example (t : Lexicon A X) (fs : List A) (x y : X) (h : Agree t fs x y) :
    Matches (fun u a => t a u) x fs ↔ Matches (fun u a => t a u) y fs :=
  ⟨fun m a ha => (h a ha).mp (m a ha), fun m a ha => (h a ha).mpr (m a ha)⟩

-- Two failed sketches can disagree on which feature is missing.
open Incommensurability.Reconstruction MasterArgument.Reconstruction in
example : (Matches Eq false [false, true] ↔ Matches Eq true [false, true]) ∧
    ¬ Agree Eq [false, true] false true := by
  simp [Matches, Agree]

end Reuse.Profiles
