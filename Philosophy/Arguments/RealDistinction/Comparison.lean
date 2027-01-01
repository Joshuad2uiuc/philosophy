module

public import Philosophy.Arguments.RealDistinction.Reconstruction

/-!
# Descartes — The real distinction of mind and body

When does a conception warrant excluding the other defining attribute and so support a
distinction?
-/

@[expose] public section
namespace Philosophy.Arguments.RealDistinction

namespace Comparison
open Reconstruction

open Created Attribute Geometry
variable {W O F : Type}

theorem one_way {m : Creation W O F} {x y : O} {d e : Idea F} {g : F}
    (r : Realizes m x d) (h : d.denies g) (es : Essential m y g) :
    x ≠ y ∧ (Realizes m y e → x ≠ y) :=
  ⟨excludes_identity r h es,fun _ => excludes_identity r h es⟩

def single (p : O → F → Prop) := ∀ x f g, p x f → p x g → f = g
def reading (builtIn rule : Bool) (p : O → F → Prop) :=
  builtIn = true ∨ rule = true → single p
def compels (builtIn rule : Bool) :=
  ∀ (p : Bool → Attribute → Prop) x y, reading builtIn rule p →
    p x thought → p y extension → x ≠ y

theorem attribute_rule (i j : Bool) :
    compels i j ↔ i = true ∨ j = true := by
  constructor
  · intro k
    exact Classical.byContradiction fun n =>
      k (fun _ _ => True) true true (fun t => (n t).elim) trivial trivial rfl
  intro a p x y z l h eq
  subst y
  exact Attribute.noConfusion (z a x _ _ l h)

theorem consistent (i j : Bool) :
    ∃ p : Bool → Attribute → Prop, reading i j p ∧ p true thought ∧ p false extension :=
  ⟨fun x g => g = if x then thought else extension,
    fun _ _ _ _ a b => a.trans b.symm,rfl,rfl⟩

theorem omission (i j : Bool) :
    reading i j (fun (_ : Unit) f => f = thought) ∧
    Realizes combined () (partialView thought) ∧
    Realizes combined () (partialView extension) ∧
    Essential combined () extension ∧ ¬ Realizes combined () (profile mind) :=
  ⟨fun _ _ _ _ a b => a.trans b.symm,mere_omission.1,mere_omission.2.1,
    mere_omission.2.2.2.2.2.1,mere_omission.2.2.2.2.2.2.1⟩

theorem triangle :
    Realizes geometry () rightOnly ∧ ¬rightOnly.denies lengthLaw ∧
    rightDenying.denies lengthLaw ∧ ¬ Realizes geometry () rightDenying ∧
    (∀ clear, Productive geometry clear → ¬clear () rightDenying) :=
  ⟨arnauld.1,id,rfl,arnauld.2.2,fun _ h c => arnauld.2.2 (h _ _ c)⟩

-- A third attribute varies even over realizations of an unextended mind.
inductive Feature where | mindMark | matterMark | other
open Feature
def sketch : Idea Feature := ⟨(· = mindMark),(· = matterMark)⟩
def exampleModel : Creation Bool Bool Feature where
  existsAt _ _ := True
  has w x f := match f with
    | mindMark => x = true
    | matterMark => x = false
    | other => w = true

def total (d : Idea F) := ∀ f, d.affirms f ∨ d.denies f

theorem limited :
    ¬total sketch ∧ Essential exampleModel false matterMark ∧
    (∀ w, Fits (exampleModel.has w true) sketch) ∧
    Realizes exampleModel true sketch ∧
    exampleModel.has true true other ∧ ¬exampleModel.has false true other ∧
    ¬Separable exampleModel true false := by
  have d : ∀ w, Fits (exampleModel.has w true) sketch := by
    intro w
    constructor <;> rintro _ rfl
    · rfl
    exact fun e => Bool.noConfusion e
  exact ⟨fun h => by simpa [sketch] using h other,fun _ _ => rfl,d,⟨true,trivial,d true⟩,
    rfl,by simp [exampleModel],fun h => h.1.elim (fun _ w => w.2 trivial)⟩

-- Two subjects. The mind can be kept alone. The body needs the mind
-- unless free. The third, unmentioned feature varies independently.
abbrev World := Bool × Bool × Bool
def creation (free : Bool) : Creation World Bool Feature where
  existsAt w x := if x then w.1 = true else
    w.2.1 = true ∧ (free = true ∨ w.1 = true)
  has w x f := exampleModel.has w.2.2 x f
def reverseIdea : Idea Feature := ⟨(· = matterMark),(· = mindMark)⟩
def alone (m : Creation W O F) (x : O) :=
  ∃ w, m.existsAt w x ∧ ∀ y, m.existsAt w y → y = x

theorem substance (b : Bool) :
    (∀ t, Fits ((creation b).has (true,true,t) true) sketch ∧
          Fits ((creation b).has (true,true,t) false) reverseIdea) ∧
    alone (creation b) true ∧ (alone (creation b) false ↔ b = true) ∧
    (Separable (creation b) true false ↔ b = true) ∧
    Realizes (creation b) true sketch ∧ Realizes (creation b) false reverseIdea ∧
    Essential (creation b) false matterMark := by
  have f (t : Bool) : Fits ((creation b).has (true,true,t) false) reverseIdea := by
    constructor <;> rintro _ rfl
    · rfl
    exact fun k => Bool.noConfusion k
  have l : alone (creation b) true := by
    refine ⟨(true,false,false),rfl,?_⟩
    intro x h
    cases x <;> simp_all [creation]
  have r : Without (creation b) false true → b = true := by
    rintro ⟨w,h,t⟩
    exact h.2.resolve_right t
  refine ⟨fun t => ⟨limited.2.2.1 t,f t⟩,l,⟨?_,?_⟩,⟨fun h => r h.2,?_⟩,
    ⟨(true,true,true),rfl,limited.2.2.1 true⟩,
    ⟨(true,true,false),⟨rfl,.inr rfl⟩,f false⟩,fun _ _ => rfl⟩
  · rintro ⟨w,h,k⟩
    exact r ⟨w,h,fun z => Bool.noConfusion (k true z)⟩
  · intro h
    refine ⟨(false,true,false),⟨rfl,.inl h⟩,?_⟩
    intro y t
    cases y <;> simp_all [creation]
  intro h
  exact ⟨⟨(true,false,true),rfl,fun p => Bool.noConfusion (show false = true from p.1)⟩,
    ⟨(false,true,true),⟨rfl,.inl h⟩,by simp [creation]⟩⟩

def complete (inventory : Bool) (m : Creation W O F) (x : O) (d : Idea F) :=
  Realizes m x d ∧ alone m x ∧ (inventory = true → total d)

theorem inventory_test (i : Bool) :
    (∃ m : Creation World Bool Feature, complete i m true sketch ∧ ¬total sketch ∧
      Essential m false matterMark) ↔ i = false := by
  constructor
  · rintro ⟨m,h,n,_⟩
    cases i
    · rfl
    exact (n (h.2.2 rfl)).elim
  rintro rfl
  have h := substance true
  exact ⟨creation true,⟨h.2.2.2.2.1,h.2.1,by simp⟩,limited.1,h.2.2.2.2.2.2⟩

-- Availability of both conceptions is compatible with a complete inventory too.
theorem full_witness :
    total (profile mind) ∧ total (profile body) ∧
    Realizes (two Eq) mind (profile mind) ∧ Realizes (two Eq) body (profile body) ∧
    Essential (two Eq) body extension :=
  ⟨fun _ => Classical.em _,fun _ => Classical.em _,
    (compatible Eq).1 _ _ rfl,(compatible Eq).1 _ _ rfl,(compatible Eq).2.2.1⟩

theorem replay (i j : Bool) :
    compels i true ∧ (compels i false ↔ i = true) ∧
    ((∃ m : Creation World Bool Feature, complete j m true sketch ∧ ¬total sketch ∧
      Essential m false matterMark) ↔ j = false) :=
  ⟨(attribute_rule i true).mpr (.inr rfl),by simp [attribute_rule],inventory_test j⟩
end Comparison

end Philosophy.Arguments.RealDistinction
end
