module

public import Philosophy.Arguments.Becoming.Readings
public import Philosophy.Arguments.Becoming.Comparison

/-!
# Hegel — Being, nothing and becoming

A contrast in the same respect and assessment distinguishes the indicated times. To distinguish
rules by that contrast, also hold the input fixed.
-/

@[expose] public section
namespace Philosophy.Arguments.Becoming

namespace Revision
open Comparison
open Comparison.Mode
-- Index a time of use and an assessment independently.
abbrev Rule (I X : Type) := I → X
def contrast {I X J : Type} (seen : X → J → Status) (a b : Rule I X) (i j : I) (atJ : J) :=
  ¬seen (a i) atJ present ∧ seen (b j) atJ present

theorem collapsed : forces absolute present present :=
  (Comparison.criterion _ _ _).mpr fun _ _ => id
theorem divided : ¬separates basic present present false true :=
  fun h => Bool.false_ne_true ((Comparison.contexts _ Comparison.indexed.1 _ _ _ _).mp h).1

theorem referents {I X J : Type} (seen : X → J → Status)
    (u : ∀ x t, basic (seen x t)) (a b : Rule I X) (i j : I) (t : J)
    (h : contrast seen a b i j t) : a i ≠ b j := by
  have f : forces basic present present :=
    (Comparison.criterion _ _ _).mpr fun _ _ => id
  exact fun e => f _ _ (u _ t) (u _ t) h.1 h.2 (congrArg (fun x => seen x t) e)

def clock (x t : Bool) : Status := fun _ => x = t
def now : Rule Bool Bool := id
theorem shared :
    (∀ x t, basic (clock x t)) ∧
    (∀ i, clock (now i) i present) ∧
    contrast clock now now false true true ∧ now false ≠ now true ∧
    ¬(∀ a b, contrast clock a b false true true → a ≠ b) :=
  ⟨fun _ _ => ⟨id,id⟩,fun _ => rfl,⟨Bool.false_ne_true,rfl⟩,Bool.false_ne_true,
    fun f => f now now ⟨Bool.false_ne_true,rfl⟩ rfl⟩

theorem same_input {I X J : Type} (seen : X → J → Status)
    (u : ∀ x t, basic (seen x t)) (a b : Rule I X) (i : I) (t : J)
    (h : contrast seen a b i i t) : a ≠ b :=
  fun e => referents _ u _ _ _ _ _ h (congrFun e i)

theorem return_test (law : Status → Prop) (u : usable law) (a b : Mode) (i : Bool) :
    separates law a b i i ↔ forces law a b := by
  simpa using (Comparison.contexts _ u a b i i)

def reading (resolve : Bool → Bool → Bool) (whenWritten whenRead : Bool) :=
  now (resolve whenWritten whenRead)
def fixed : Bool → Bool → Bool := fun original _ => original
def fresh : Bool → Bool → Bool := fun _ current => current
def saysNight (r : Bool → Bool → Bool) (sent received : Bool) :=
  reading r sent received = false

theorem inscription :
    (∀ i, reading fixed i i = reading fresh i i) ∧
    saysNight fixed false false ∧ saysNight fresh false false ∧
    saysNight fixed false true ∧ ¬saysNight fresh false true ∧
    ¬clock (reading fixed false true) true present ∧
    clock (reading fresh false true) true present :=
  ⟨fun _ => rfl,rfl,rfl,rfl,fun e => Bool.false_ne_true e.symm,Bool.false_ne_true,rfl⟩

theorem crossing (i j : Bool) :
    (∀ a b, contrast clock a b i j true → a ≠ b) ↔ i = j := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    let f := fun k => decide (k = j)
    have t : contrast clock f f i j true := by simp [contrast,clock,f,n]
    exact h f f t rfl
  · rintro rfl a b t
    exact same_input _ shared.1 _ _ _ _ t

theorem hold_laws (law : Status → Prop) (u : usable law) :
    forces law present present ∧ ¬separates law present present false true :=
  ⟨(Comparison.criterion _ _ _).mpr fun _ _ => id,
    fun h => Bool.false_ne_true ((Comparison.contexts _ u _ _ _ _).mp h).1⟩

theorem blank :
    Reconstruction.ForcesBoth Reconstruction.blank Reconstruction.Role.being Reconstruction.Role.nothing ∧
    ¬Reconstruction.OnContents Reconstruction.blank Reconstruction.pass ∧
    ¬(∀ a b, contrast clock a b false true true → a ≠ b) :=
  ⟨Comparison.archived.1,Comparison.archived.2,shared.2.2.2.2⟩

def compliant (a b : Rule Bool Bool) :=
  (clock (a false) false present ∧ clock (b true) true present) ∧
    contrast clock a b false true true
theorem partial_evidence : compliant now now ∧
    ∃ a b, compliant a b ∧ a ≠ b ∧ a false = now false ∧ b true = now true := by
  refine ⟨⟨⟨rfl,rfl⟩,shared.2.2.1⟩,fun _ => false,fun _ => true,
    ⟨⟨rfl,rfl⟩,Bool.false_ne_true,rfl⟩,?_,rfl,rfl⟩
  exact fun h => Bool.false_ne_true (congrFun h false)

theorem total_evidence (a b : Rule Bool Bool) (h : ∀ t, clock (a t) t present)
    (k : ∀ t, clock (b t) t present) : a = b :=
  funext fun t => (show a t = t from h t).trans (show b t = t from k t).symm

def atScale {X Y : Type} (bucket : X → Y) (x t : X) : Status :=
  fun _ => bucket x = bucket t

theorem grain {X Y : Type} (bucket : X → Y) (x y : X) :
    (¬atScale (fun z => z) x y present ∧ atScale (fun z => z) y y present ∧
     ¬atScale bucket x y present ∧ atScale bucket y y present) ↔ bucket x ≠ bucket y :=
  ⟨fun h => h.2.2.1,fun h => ⟨fun e => h (congrArg bucket e),rfl,h,rfl⟩⟩

def hour (m : Nat) := m / 60

theorem minutes :
    ¬atScale id 61 75 present ∧ atScale id 75 75 present ∧
    atScale hour 61 75 present ∧ atScale hour 75 75 present ∧
    ¬atScale id 59 75 present ∧ ¬atScale hour 59 75 present := by
  unfold atScale hour
  decide

theorem exact_projection {X Y : Type} (bucket : X → Y) :
    (∀ x y, ¬atScale id x y present → ¬atScale bucket x y present) ↔
      Function.Injective bucket := by
  constructor
  · intro h x y e
    exact Classical.byContradiction (fun n => h x y n e)
  · exact fun h _ _ n e => n (h e)

end Revision

end Philosophy.Arguments.Becoming
end
