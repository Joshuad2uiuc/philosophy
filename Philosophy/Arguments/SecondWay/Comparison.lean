module

public import Philosophy.Arguments.SecondWay.Reconstruction

/-!
# Aquinas — The Second Way

Does the dependence in the stated order license inferring that the specified effect must fail?
-/

@[expose] public section
namespace Philosophy.Arguments.SecondWay

namespace Comparison
open Reconstruction
inductive Cause where | worker | a | b | first | secondary | flame deriving DecidableEq
open Cause
abbrev Way := List Cause
abbrev Scope := List Cause → Way → Way → Bool
def fixed : Scope := fun _ actual w => decide (w = actual)
def broad : Scope := fun _ _ _ => true
def loss (scope : Scope) (need : List Cause) (act : Way) (others : List Way) (cut : Way) :=
  (act::others).all fun w => !scope need act w || cut.any fun x => decide (x ∈ w)
def tests (scope : Scope) :=
  let tools := loss scope
  let act := [worker,a]
  let reserve := [[worker,b]]
  let created := [first,secondary]
  let direct := [[first]]
  [tools [] act [] [worker], tools act act reserve [a], tools [] act reserve [a],
   tools [] act reserve [worker], tools act act reserve [b],
   tools created created direct [secondary], tools [] created direct [secondary],
   tools [] created direct [first]]
theorem present : tests fixed =
    [true,true,true,true,false,true,true,true] := by decide
theorem result : tests broad =
    [true,false,false,true,false,false,false,true] := by decide

variable {N W : Type} {R : N → N → Prop} {effect : N}
def survives (order : N → N → Prop) (target : N) (removed : N → Prop) :=
  ∃ onNow, Supported order onNow ∧ onNow target ∧ ∀ x, removed x → ¬ onNow x
theorem operational (removed : N → Prop) :
    survives R effect removed ↔ ∀ x, removed x → ¬ Route R x effect := by
  constructor
  · rintro ⟨u,h,v,d⟩ x off p; exact removal h p (d x off) v
  · intro h
    exact ⟨fun x => Route R x effect, fun _ _ e p => .step e p, .same _,h⟩
theorem infinite :
    survives regress 0 (First regress) ∧
    (∀ k : Nat, ¬survives regress 0 (fun x => x = k)) ∧
    ¬∃ r, First regress r := by
  have h := endless.2.2.2.2.1
  refine ⟨⟨fun _ => True,endless.2.2.2.1,trivial,fun x p _ => h ⟨x,p⟩⟩,?_,h⟩
  intro k s
  apply (operational _).mp s k rfl
  cases k with
  | zero => exact .same _
  | succ n => exact .step (Nat.zero_lt_succ n) (.same 0)

def matching : Scope := fun need _ w => need.all fun x => decide (x ∈ w)
theorem revised : tests matching =
    [true,true,false,true,false,true,false,true] := by decide
theorem multiple :
    let check := fun need cut => loss matching need [worker,a] [[worker,b],[flame]] cut
    check [worker,a] [a] = true ∧ check [worker] [a] = false ∧
    check [worker] [a,b] = true ∧ check [] [a,b] = false := by decide
theorem witness (s : Scope) (n act cut : Way) (other : List Way) :
    loss s n act other cut = false ↔ ∃ w ∈ act::other,
    s n act w = true ∧ ∀ x ∈ cut, x ∉ w := by
  unfold loss; rw [List.all_eq_false]; simp

def possible (ways : W → N → N → Prop) (eligible : W → Prop) (e : N) :=
  ∃ w, eligible w ∧ survives (ways w) e (First (ways w))
theorem cost (ways : W → N → N → Prop) (eligible : W → Prop) (e : N) :
    ¬possible ways eligible e ↔
    ∀ w, eligible w → ∃ x, First (ways w) x ∧ Route (ways w) x e := by
  constructor
  · intro h w hw
    apply Classical.byContradiction
    intro no
    exact h ⟨w,hw,(operational _).mpr (fun x p q => no ⟨x,p,q⟩)⟩
  · rintro h ⟨w,hw,s⟩
    obtain ⟨x,p,q⟩ := h w hw
    exact (operational _).mp s x p q
theorem grounded (ways : W → N → N → Prop) (eligible : W → Prop) (e : N)
    (inlet : ∀ w, eligible w → ∃ x, ways w x e)
    (base : ∀ w, eligible w → Grounded (ways w) e) :
    ¬possible ways eligible e := by
  apply (cost ways eligible e).mpr
  intro w hw; obtain ⟨x,hx⟩ := inlet w hw
  obtain ⟨r,fr,p,_⟩ := first_for_effect hx (base w hw) (active:=fun _ => True)
    (fun _ _ _ _ => trivial) trivial
  exact ⟨r,fr,p⟩

def simple (x y : Nat) := x = 1 ∧ y = 0
def choice (w : Bool) := if w then regress else simple
theorem backup :
    ¬ possible choice (fun w => w = false) 0 ∧ possible choice (fun _ => True) 0 := by
  refine ⟨(cost _ _ _).mpr ?_, true,trivial,infinite.1⟩
  rintro w rfl
  change ∃ x, First simple x ∧ Route simple x 0
  exact ⟨1,⟨fun _ h => Nat.noConfusion h.2,0,rfl,rfl⟩,.step ⟨rfl,rfl⟩ (.same 0)⟩
end Comparison

end Philosophy.Arguments.SecondWay
end
