module

public import Philosophy.Arguments.Counterparts.Readings
public import Philosophy.Arguments.Counterparts.Comparison

/-!
# Lewis — Counterparts and accidental properties

Use preservation of the complete specified internal structure as the comparison for duplicates.
-/

@[expose] public section
namespace Philosophy.Arguments.Counterparts

namespace Revision

open Comparison Reconstruction

-- Labels are reversed at the second site.
def kind (w i : Bool) := w != i
def distance (sep : Bool → Nat) (w i j : Bool) := if i = j then 0 else sep w
def matchParts (sep : Bool → Nat) (u v : Bool) :=
  ∃ f : Bool → Bool, (∀ x, f (f x) = x) ∧
    (∀ x, kind u x = kind v (f x)) ∧
    ∀ x y, distance sep u x y = distance sep v (f x) (f y)

theorem matching (sep : Bool → Nat) (u v : Bool) :
    matchParts sep u v ↔ sep u = sep v := by
  constructor
  · rintro ⟨f,inv,_,h⟩
    have ne : f false ≠ f true := fun e => Bool.false_ne_true
      ((inv _).symm.trans ((congrArg f e).trans (inv _)))
    simpa [distance,ne] using h false true
  · intro eq
    refine ⟨fun x => kind v (kind u x),?_,?_,?_⟩
    · cases u <;> cases v <;> decide
    · cases u <;> cases v <;> decide
    · intro x y
      cases u <;> cases v <;> cases x <;> cases y <;> simp [distance,kind,eq]

def system {R : Type} (index : Bool → R) : Block Bool Bool R :=
  ⟨fun w x => x == w,index,fun w _ => !w⟩

theorem raw : generic (system id) := by
  intro u v _ _ _ _ e
  exact congrArg Bool.not (show u = v from e)

theorem raw_range : specific (system id) :=
  ((Comparison.decomposition _).mp raw).1

theorem diagnostic (sep : Bool → Nat) :
    ¬ specific (system sep) ↔ matchParts sep false true := by
  have cat : categorical (system sep) := fun _ _ _ _ _ => rfl
  rw [matching]
  constructor
  · intro fails
    apply Classical.byContradiction
    intro ne
    apply fails
    refine ((Comparison.decomposition _).mp ?_).1
    intro u v x y _ _ e
    change sep u = sep v at e
    cases u <;> cases v <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim
  · intro same ok
    have g := (Comparison.decomposition _).mpr ⟨ok,cat⟩
    have h := g false true false true rfl rfl same
    contradiction

theorem probes :
    ¬ specific (system (fun _ => 1)) ∧
    specific (system (fun w => if w then 2 else 1)) := by
  have d := diagnostic (fun w => if w then 2 else 1)
  rw [matching] at d
  exact ⟨(diagnostic _).mpr ((matching _ _ _).mpr rfl),
    Classical.byContradiction fun n => (by decide : (1:Nat) ≠ 2) (d.mp n)⟩

def arrow (x y : Bool) := x && !y

theorem tension :
    (∀ x, kind false x = kind true (!x)) ∧
    (∀ x y, arrow x y = arrow (id x) (id y)) ∧
    ¬ ∃ f : Bool → Bool, (∀ x, kind false x = kind true (f x)) ∧
      ∀ x y, arrow x y = arrow (f x) (f y) := by
  refine ⟨by decide,fun _ _ => rfl,?_⟩
  rintro ⟨f,h,k⟩
  have yes := h true
  have no := h false
  have clash := k true false
  cases a : f true <;> cases b : f false <;> simp [kind,arrow,a,b] at *

theorem returned {W A R D : Type} (b : Block W A R) (label : W → D)
    (whole : ∀ u v x, b.live u x → b.live v x → b.part u = b.part v)
    (stable : ∀ u v, b.part u = b.part v → label u = label v)
    (ok : specific {b with part := label}) (cat : categorical b) :
    ∀ w x i, ¬ Accidental (scene b) Eq w x i := by
  apply Comparison.shared b whole _ cat
  exact fun u v x hx e h => ok u v x hx (stable u v e) h

theorem exact_labels {W A R D : Type} (b : Block W A R) (label : W → D)
    (same : ∀ u v, b.part u = b.part v ↔ label u = label v) :
    specific {b with part := label} ↔ specific b :=
  ⟨fun ok u v x hx e h => ok u v x hx ((same u v).mp e) h,
   fun ok u v x hx e h => ok u v x hx ((same u v).mpr e) h⟩

end Revision

end Philosophy.Arguments.Counterparts
end
