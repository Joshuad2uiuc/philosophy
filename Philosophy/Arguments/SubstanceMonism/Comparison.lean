module

public import Philosophy.Arguments.SubstanceMonism.Reconstruction

/-!
# Spinoza — Substance monism

When can one exclude two distinct substances on the basis of the attributes through which they
are conceived?
-/

@[expose] public section
namespace Philosophy.Arguments.SubstanceMonism

namespace Comparison
open Reconstruction
abbrev Profile := Bool × Bool × Bool
def C : Profile := (true,false,false)
def D : Profile := (false,true,false)
def CD : Profile := (true,true,false)
def DE : Profile := (false,true,true)
def CE : Profile := (true,false,true)
def Full : Profile := (true,true,true)
def EmptyProfile : Profile := (false,false,false)
def common (x y : Profile) : Profile := (x.1 && y.1,x.2.1 && y.2.1,x.2.2 && y.2.2)
abbrev Reading := Profile → Profile → Bool
-- A reading returns true exactly when it can exclude two distinct bearers.
def whole (x y : Profile) := decide (x = y)
def each (x y : Profile) := decide (common x y ≠ EmptyProfile)
def barred (f : Reading) (xs ys : List Profile) (key := EmptyProfile) (_modes := false) :=
  xs.all fun x => ys.all fun y =>
    f x y || decide (common key (common x y) ≠ EmptyProfile)
def tests (f : Reading) :=
  [barred f [CD] [CD], barred f [C] [C] EmptyProfile true,
   barred f [C] [D], barred f [CD] [DE], barred f [CD] [DE] D,
   barred f [Full] [C], barred f [Full] [C] Full,
   barred f [C,CD] [C,CD], barred f [C,CD,CE,Full] [D,CD,DE,Full] Full]
theorem profiles : tests whole =
    [true,true,false,false,true,false,true,false,false] := by decide
theorem essence : tests each =
    [true,true,false,true,true,true,true,true,false] := by decide

def privateMark (x y : Profile) :=
  decide (common x y = x ∨ common x y = y)
theorem one_each : tests privateMark =
    [true,true,false,false,true,true,true,true,false] := by decide
theorem language :
    barred privateMark [C,CD,CE,Full] [C,CD,CE,Full] = false ∧
    privateMark CD CE = false ∧ each CD CE = true := by decide

variable {W S A : Type} {m : Account W S A} {g : S}
def distinctive (r : Account W S A) :=
  ∀ w x, r.sub w x → ∃ a, r.has x a ∧ ∀ y, r.sub w y → r.has y a → x = y
def affirmative (r : Account W S A) :=
  ∀ w x y, r.sub w x → r.sub w y → (∀ a, r.has x a → r.has y a) → x = y
theorem weaker (p : P5 m) (ex : Expressed m) : distinctive m := by
  intro w x hx; obtain ⟨a,h⟩ := ex w x hx
  exact ⟨a,h,fun y hy k => p w x y hx hy ⟨a,h,k⟩⟩
theorem weaken (p : distinctive m) : affirmative m := by
  intro w x y hx hy inc; obtain ⟨a,h,u⟩ := p w x hx
  exact u y hy (inc a h)
theorem sufficient (p : affirmative m) (full : Absolute m g) (nec : Necessary m g)
    (r : Realizable m) (w : W) : P14 m g w := by
  have one (v : W) (x : S) (hx : m.sub v x) : x = g :=
    p v x g hx (nec v) (fun a _ => full a)
  refine ⟨⟨nec w,one w⟩,?_⟩
  intro x h; obtain ⟨v,hx⟩ := r x h
  exact one v x hx
-- A positive description can use all the bearer’s actual attributes.
def describes (r : Account W S A) :=
  ∀ w x, r.sub w x → ∃ d : A → Prop,
    (∀ a, d a → r.has x a) ∧
    ∀ y, r.sub w y → (∀ a, d a → r.has y a) → x = y
theorem exact_price : describes m ↔ affirmative m := by
  constructor
  · intro h w x y hx hy k; obtain ⟨d,t,u⟩ := h w x hx
    exact u y hy (fun a ha => k a (t a ha))
  · intro h w x hx
    exact ⟨m.has x,fun _ ha => ha,fun y => h w x y hx⟩

inductive Letter where | c | d | e deriving DecidableEq
open Letter
def crossing : Account Unit Bool Letter :=
  ⟨fun _ _ => True, fun x a => if x then a ≠ c else a ≠ e, fun _ => True⟩
theorem leibniz : distinctive crossing ∧ ProfileIdentity crossing ∧ ¬P5 crossing ∧
    Realizable crossing ∧ Expressed crossing ∧ (∀ x, Necessary crossing x) := by
  have p : distinctive crossing := by
    intro _ x _
    cases x
    · refine ⟨c,by simp [crossing],?_⟩
      intro y _ h; cases y <;> simp [crossing] at *
    · refine ⟨e,by simp [crossing],?_⟩
      intro y _ h; cases y <;> simp [crossing] at *
  refine ⟨p, fun w x y hx hy h => weaken p w x y hx hy (fun a => (h a).mp),?_,
     fun _ _ => ⟨(),trivial⟩,fun _ _ _ => ⟨d,?_⟩,fun _ _ => trivial⟩
  · intro h
    have := h () false true trivial trivial ⟨d,by simp [crossing],by simp [crossing]⟩
    contradiction
  · simp [crossing]

def circle : Account Unit Letter Letter := ⟨fun _ _ => True,fun x a => x ≠ a,fun _ => True⟩
theorem joint : describes circle ∧ ¬ distinctive circle := by
  constructor
  · apply exact_price.mpr
    intro _ x y _ _ h
    apply Classical.byContradiction
    intro ne; exact h y ne rfl
  · intro h
    obtain ⟨a,t,u⟩ := h () c trivial
    cases a
    · exact t rfl
    · exact Letter.noConfusion (u e trivial (by simp [circle]))
    · exact Letter.noConfusion (u d trivial (by simp [circle]))

def subsetAccount : Account Unit Bool Letter :=
  ⟨fun _ _ => True,fun x a => x = true ∨ a = c,fun _ => True⟩
theorem remains :
    ProfileIdentity subsetAccount ∧ Expressed subsetAccount ∧ Absolute subsetAccount true ∧
    Necessary subsetAccount true ∧ Realizable subsetAccount ∧
    ¬P14 subsetAccount true () := by
  refine ⟨?_,fun _ _ _ => ⟨c,.inr rfl⟩,fun _ => .inl rfl,fun _ => trivial,
    fun _ _ => ⟨(),trivial⟩,fun h => Bool.noConfusion (h.1.2 false trivial)⟩
  intro _ x y _ _ h
  have := h d; cases x <;> cases y <;> simp [subsetAccount] at *

def grasp (a b : Letter) := a = b
theorem independent : (∀ a, grasp a a ∧ ∀ b, grasp a b → a = b) ∧
    Shares crossing false true ∧ ¬ SameProfile crossing false true := by
  refine ⟨fun _ => ⟨rfl,fun _ h => h⟩, ⟨d,by simp [crossing],by simp [crossing]⟩,?_⟩
  intro h; have := h c; simp [crossing] at this
theorem positive : distinctive single ∧ P14 single false false := by
  refine ⟨?_,?_⟩
  · intro w x h; refine ⟨0,trivial,?_⟩
    intro y hy _; exact h.trans hy.symm
  · exact ⟨⟨rfl,fun _ h => h⟩,fun _ h => h⟩

def identifies (r : Account W S A) (a : A) (name : S) :=
  ∀ w x, r.sub w x → r.has x a → x = name
theorem licensed (a : A) (name : S) (p : identifies m a name) (w : W) (x y : S)
    (hx : m.sub w x) (hy : m.sub w y) (tx : m.has x a) (ty : m.has y a) : x = y :=
  (p w x hx tx).trans (p w y hy ty).symm
theorem no_name : ¬ ∃ name, identifies crossing d name := by
  rintro ⟨x,h⟩
  exact Bool.noConfusion
    (licensed d x h () false true trivial trivial (by simp [crossing]) (by simp [crossing]))
end Comparison

end Philosophy.Arguments.SubstanceMonism
end
