module

public import Philosophy.Arguments.ShipOfTheseus.Readings
public import Philosophy.Arguments.ShipOfTheseus.Comparison

/-!
# Plutarch and Hobbes — The Ship of Theseus

State what kind of thing persists and check that its criterion can separate contemporaneous
rivals.
-/

@[expose] public section
namespace Philosophy.Arguments.ShipOfTheseus

namespace Revision
open Comparison
structure History where
  path : Path
  swapped : Bool
  united : Bool
-- In the new use endKit tracks replacements before the first two tokens
-- are optionally exchanged. Codes 0..3 are the four original tokens.
def mark (i : Nat) (b : Bool) := if b then i + 4 else i
def items (k : Kit) := [mark 0 k.hull,mark 1 k.bolt,mark 2 k.rudder,mark 3 k.shaft]
def order (x : History) :=
  let k := x.path.endKit
  if x.swapped then [mark 1 k.bolt,mark 0 k.hull,mark 2 k.rudder,mark 3 k.shaft]
  else items k
def mass (x : History) := x.united = true ∧ ∀ a, a ∈ order x ↔ a ∈ items original
def figure (x : History) := x.united = true ∧ order x = items original
inductive Kind where | organism | matter
def same : Kind → History → Prop
  | .organism,x => live x.path
  | .matter,x => mass x

theorem exact_stock (x : History) : mass x ↔ x.united = true ∧ restored x.path := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u,?_⟩
    have a := (h 0).mpr (by decide)
    have b := (h 1).mpr (by decide)
    have c := (h 2).mpr (by decide)
    have d := (h 3).mpr (by decide)
    rcases x with ⟨⟨s,⟨w,x,y,z⟩⟩,p,m⟩
    cases p <;> cases w <;> cases x <;> cases y <;> cases z <;>
      simp [order,items,mark,original,restored] at a b c d ⊢
  · rintro ⟨u,h⟩
    refine ⟨u,?_⟩
    unfold restored at h
    intro i
    simp [order,h,items,original,mark]
    split <;> simp [or_left_comm]
def growth : History := ⟨partialFix,false,true⟩
def moved : History := ⟨idle,true,true⟩
theorem old : live growth.path ∧ ¬restored growth.path :=
  ⟨Comparison.local_tests.1.2.1,Comparison.local_tests.2.1.2.1⟩
theorem probe : same .organism growth ∧ ¬same .matter growth :=
  ⟨old.1,fun h => old.2 ((exact_stock growth).mp h).2⟩

theorem permutation : mass moved ∧ ¬figure moved ∧ ¬mass { moved with united := false } :=
  ⟨(exact_stock _).mpr ⟨rfl,rfl⟩,by simp [figure,moved,idle,order,items,original,mark],by simp [mass]⟩

def project (x : Path) : History := ⟨x,false,true⟩

theorem return_ship (x : Path) :
    (same .organism (project x) ↔ live x) ∧ (same .matter (project x) ↔ restored x) ∧
    (figure (project x) ↔ restored x) := by
  have a : mass (project x) ↔ restored x :=
    (exact_stock _).trans ⟨And.right,fun h => ⟨rfl,h⟩⟩
  refine ⟨Iff.rfl,a,fun h => a.mp ⟨h.1,fun i => by rw [h.2]⟩,fun h => ⟨rfl,?_⟩⟩
  unfold restored at h
  simp [order,project,h]

def route (k : Kind) (x : Path) := same k (project x)
theorem collision :
    (∀ k, label (route k) sail ≠ label (route k) dock) ∧
    ¬∃ f : Path → Nat, f sail ≠ f dock ∧ ∀ x k, route k x → f x = f idle := by
  obtain ⟨d,u,v,w,r,_,_,_⟩ := Comparison.two
  constructor
  · intro k
    apply (Comparison.apart _ d).mpr
    cases k with
    | organism => exact fun a => v a.2
    | matter => exact fun a => w ((return_ship _).2.1.mp a.1)
  · rintro ⟨f,ne,h⟩
    exact ne ((h sail .organism u).trans (h dock .matter ((return_ship _).2.1.mpr r)).symm)

def separates (k : Kind) (F : Path → Prop) :=
  ∀ x y, F x → F y → distinct x y → label (route k) x ≠ label (route k) y

theorem mass_safe (F : Path → Prop) : separates .matter F := by
  intro x y _ _ d
  apply (Comparison.apart _ d).mpr
  rintro ⟨hx,hy⟩
  exact d (((return_ship _).2.1.mp hx).trans ((return_ship _).2.1.mp hy).symm)

theorem life_limit (F : Path → Prop) :
    separates .organism F ↔ ∀ x y, F x → F y → live x → live y → x.endKit = y.endKit := by
  constructor
  · intro h x y a b u v
    exact Classical.byContradiction fun n => (Comparison.apart _ n).mp (h x y a b n) ⟨u,v⟩
  · intro h x y a b d
    exact (Comparison.apart _ d).mpr fun t => d (h x y a b t.1 t.2)

theorem fork : ¬separates .organism (fun x => x = idle ∨ x = sail) := by
  intro h
  have e := (life_limit _).mp h idle sail (.inl rfl) (.inr rfl) Comparison.local_tests.1.1 Comparison.two.2.1
  cases e

end Revision

end Philosophy.Arguments.ShipOfTheseus
end
