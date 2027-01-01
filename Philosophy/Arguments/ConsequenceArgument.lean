module

public import Philosophy.Arguments.ConsequenceArgument.Readings
public import Philosophy.Arguments.ConsequenceArgument.Comparison

/-!
# Van Inwagen — The consequence argument

Evaluate an intended effort against its relevant distribution for claims about reliable
ability.
-/

@[expose] public section
namespace Philosophy.Arguments.ConsequenceArgument

namespace Revision
open Comparison

open Reconstruction History
open scoped Classical
abbrev Claim := Region History
noncomputable def count (p : Claim) (x : History) (n : Nat) := if p x then n else 0
def safe (a b c : History) (x y z : Nat) (p : Claim) :=
  x+y+z ≤ 2*(count p a x + count p b y + count p c z)
def fixed (s : Offer) (x y : Nat) : Operator History :=
  fun p => p actual ∧ ∀ i, (menu s).available () i →
    safe (s.act i).a (s.act i).b actual x y 0 p
def power (s : Offer) (x y : Nat) (p : Claim) := ¬fixed s x y p
def aim := offered ⟨actual,skip⟩ (alone actual) false
abbrev missed := toast

theorem inherited : might aim missed ∧ ¬would aim missed ∧
    (menu aim).outcomes () false actual :=
  ⟨(possible aim missed (setup aim).2.2.2.1).mpr
    ⟨false,.inl rfl,.inr (fun h => h rfl)⟩,
   fun h => h ⟨(setup aim).2.2.2.1,fun ⟨_,i,t,b⟩ => by
      have e : i = false := t.resolve_right Bool.false_ne_true
      subst i
      exact b actual (.inl rfl) (setup aim).2.2.2.1⟩,.inl rfl⟩
theorem margin (x y : Nat) : power aim x y missed ↔ y > x := by
  simp [power,fixed,menu,aim,offered,safe,count,missed,toast]
  omega
theorem putt : power aim 9 (1+90) missed ∧ ¬power aim 9 1 missed :=
  ⟨(margin ..).mpr (by decide),fun h => (by decide : ¬1 > 9) ((margin ..).mp h)⟩

theorem tally (a b : History) (x y : Nat) (p : Claim) :
    safe a b actual x y 0 p ↔
    (x = y ∧ (x = 0 ∨ p a ∨ p b)) ∨ (x > y ∧ p a) ∨ (x < y ∧ p b) := by
  by_cases ha : p a <;> by_cases hb : p b <;> simp [safe,count,ha,hb] <;> omega

theorem balanced (s : Offer) (p : Claim) (h : p actual) :
    power s 1 1 p ↔ would s p := by
  rw [force s p h]
  simp [power,fixed,tally,menu,h]; grind

theorem old_panel :
    ¬power locked 1 1 law ∧ ¬power contingent 1 1 law ∧ power alternate 1 1 law ∧
    ¬power chance 1 1 law ∧ ¬power different 1 1 toast ∧
    ¬power (luck false) 1 1 law ∧ power (luck true) 1 1 law := by
  simp only [balanced _ law rfl,balanced _ toast (setup aim).2.2.2.1]
  exact second

theorem unequal (s : Offer) {x y : Nat} (d : x ≠ y) : Beta (fixed s x y) := by
  intro p q h k
  refine ⟨k.1 h.1,fun i u => ?_⟩
  have r := h.2 i u
  have t := k.2 i u
  rcases Nat.lt_or_gt_of_ne d with l|l
  · simp [tally,d,l,Nat.not_lt.mpr (Nat.le_of_lt l),implies] at r t ⊢
    exact t r
  simp [tally,d,l,Nat.not_lt.mpr (Nat.le_of_lt l),implies] at r t ⊢
  exact t r

def three (x y z : Nat) : Operator History :=
  fun p => p actual ∧ safe actual otherToast skip x y z p
theorem divided :
    three 9 46 45 toast ∧ three 9 46 45 (implies toast law) ∧
    ¬three 9 46 45 law ∧ ¬Beta (three 9 46 45) := by
  have a : three 9 46 45 toast := by simp [three,safe,count,toast]
  have b : three 9 46 45 (implies toast law) := by
    simp [three,safe,count,toast,law,point,implies]
  have c : ¬three 9 46 45 law := by simp [three,safe,count,law,point]
  exact ⟨a,b,c,fun h => c (h toast law a b)⟩

theorem boundary (x y z : Nat) :
    Beta (three x y z) ↔ x ≥ y + z ∨ y > x + z ∨ z > x + y := by
  constructor
  · intro b
    apply Classical.byContradiction
    intro h
    have t : three x y z toast := by
      simp [three,safe,count,toast]
      omega
    have u : three x y z (implies toast law) := by
      simp [three,safe,count,toast,law,point,implies]
      omega
    have v := b toast law t u
    simp [three,safe,count,law,point] at v
    omega
  intro r p q h k
  refine ⟨k.1 h.1,?_⟩
  have a := h.1
  have b := k.1 a
  have c := h.2
  have d := k.2
  by_cases u : p otherToast <;> by_cases v : p skip <;>
   by_cases w : q otherToast <;> by_cases t : q skip <;>
    simp [safe,count,implies,a,b,u,v,w,t] at c d ⊢ <;> omega

theorem tie :
    ¬Beta (three 0 1 1) ∧ Beta (three 1 1 0) :=
  ⟨fun h => (by decide : ¬ (0 ≥ 1+1 ∨ 1 > 0+1 ∨ 1 > 0+1)) ((boundary ..).mp h),
   (boundary ..).mpr (.inl (by decide))⟩

theorem stable (x y z : Nat) : Closure (three x y z) := by
  intro p q h t
  refine ⟨t _ h.1,?_⟩
  have mono (a : History) (n : Nat) : count p a n ≤ count q a n := by
    by_cases hp : p a
    · simp [count,hp,t _ hp]
    simp [count,hp]
  have r := h.2
  have a := mono actual x
  have b := mono otherToast y
  have c := mono skip z
  unfold safe at r ⊢
  omega

theorem mixed (x y z : Nat) (p q : Claim) (h : Box p)
    (k : three x y z (implies p q)) : three x y z q :=
  stable x y z _ _ k (fun v j => j (h v))

theorem argument (x y z : Nat) (H L p : Claim) (d : Determines H L p)
    (h : Box H) (k : three x y z L) : three x y z p :=
  stable x y z _ _ k (fun v j => d v ⟨h v,j⟩)

theorem cost :
    ¬three 9 46 45 law ∧
    (∀ p, p actual → three 9 1 0 p) ∧
    (¬Box toast) :=
  ⟨divided.2.2.1,fun p h => ⟨h,by simp [safe,count,h]; omega⟩,fun h => h _ rfl⟩

theorem regroup (x y z : Nat) (p : Claim) (h : p otherToast ↔ p skip) :
    three x y z p ↔ fixed aim x (y+z) p := by
  simp [three,fixed,menu,aim,offered,safe,count,h]
  split <;> split <;> omega

def forked := offered ⟨otherToast,skip⟩ (alone actual) false
theorem tie_menu : ¬Beta (fixed forked 1 1) := by
  have e : fixed forked 1 1 = three 0 1 1 := by
    funext p
    apply propext
    simp [fixed,three,menu,forked,offered,safe,count]
  rw [e]
  exact tie.1

end Revision

end Philosophy.Arguments.ConsequenceArgument
end
