module

public import Philosophy.Arguments.SkepticalTrilemma.Reconstruction

/-!
# Agrippa — The skeptical trilemma

Does this defender have a route that answers the charge of perpetually borrowing support?
-/

@[expose] public section
namespace Philosophy.Arguments.SkepticalTrilemma

namespace Comparison
open Reconstruction

open Claim
inductive View where | finite | recite | ordered deriving DecidableEq
open View
variable {X : Type}
def admit (v : View) (r : X → X → Prop) (available : X → Prop)
    (responsive : X → X → Prop) (x y : X) :=
  r x y ∧ available y ∧ (v ≠ recite → responsive x y)
def route (v : View) (n : X → X → Prop) (b : X → Prop) (x : X) :=
  (∃ y, Reach n x y ∧ b y) ∨ (v ≠ finite ∧ regress n x)
def noneGiven (_ : X) := False

theorem unrestricted (v : View) (n : X → X → Prop) :
    admit v n (fun _ => True) (fun _ _ => True) = n := by
  funext x y
  simp [admit]

theorem start (v : View) :
    ¬ route v (fun _ _ => False) noneGiven pores ∧
    route v observe (· = emanations) pores ∧
    ¬route v mutualSupport noneGiven pores ∧
    route v mutualSupport (· = emanations) pores ∧
    ¬ grounded mutualSupport (· = emanations) pores := by
  refine ⟨?_,.inl ⟨emanations,.step .here ⟨rfl,rfl⟩,rfl⟩,?_,
    .inl ⟨emanations,.step .here (by intro h; cases h),rfl⟩,
    failure_iff.mpr (.inr (.inl borrowed_credit.1))⟩
  · rintro (⟨_,_,h⟩|⟨_,_,k,_⟩)
    · exact h
    exact k.2 0
  rintro (⟨_,_,h⟩|⟨_,f,k,l⟩)
  · exact h
  have a := l 0 1 (by decide)
  have b := l 1 2 (by decide)
  have c := l 0 2 (by decide)
  cases h : f 0 <;> cases j : f 1 <;> cases t : f 2 <;> simp_all

theorem line (v : View) :
    route v Reconstruction.next noneGiven 0 ↔ v ≠ finite :=
  ⟨fun h => (h.resolve_left (by simp [noneGiven])).1,fun h => .inr ⟨h,infinitist.1⟩⟩

-- The offered reply to 0 is 2. The rest are in their proper places.
def outOfOrder (i j : Nat) := j = if i = 0 then 2 else i+1
theorem stock (v : View) :
    route v (admit v Reconstruction.next (fun _ => True) outOfOrder) noneGiven 0 ↔ v = recite := by
  constructor
  · rintro (⟨_,_,h⟩|⟨_,f,⟨e,k⟩,_⟩)
    · exact h.elim
    have d := k 0
    rw [e] at d
    simp [admit,Reconstruction.next,outOfOrder] at d
    grind
  rintro rfl
  exact .inr ⟨by decide,id,⟨rfl,fun _ => ⟨rfl,trivial,fun h => (h rfl).elim⟩⟩,
    fun _ _ l => Nat.ne_of_lt l⟩

def choice (i j : Nat) := Reconstruction.next i j ∧ i ≠ 1 ∨ i = 0 ∧ j = 2
def success : Nat → Nat
  | 0 => 0
  | n+1 => n+2

theorem option (v : View) :
    stop choice 0 ∧ (route v choice noneGiven 0 ↔ v ≠ finite) ∧
    ¬ grounded choice noneGiven 0 := by
  have k : stop choice 0 := by
    exact ⟨1,.step .here (.inl ⟨rfl,by decide⟩),by simp [leaf,choice]⟩
  refine ⟨k,⟨fun h => (h.resolve_left (by simp [noneGiven])).1,
    fun h => .inr ⟨h,success,⟨rfl,?_⟩,?_⟩⟩,?_⟩
  · intro n; cases n <;> simp [success,choice,Reconstruction.next]
  · intro i j t; cases i <;> cases j <;> simp_all [success] <;> omega
  exact failure_iff.mpr (.inl ⟨1,.step .here (.inl ⟨rfl,by decide⟩),
    by simp [leaf,choice],id⟩)

def fan : Option Nat → Option Nat → Prop
  | none, some _ => True
  | some i, some j => i = j+1
  | _,_ => False

def prefixes (r : X → X → Prop) (x : X) :=
  ∀ n, ∃ f : Nat → X, f 0 = x ∧ (∀ i, i < n → r (f i) (f (i+1))) ∧
      (∀ i j, i < j → j ≤ n → f i ≠ f j)

theorem fork (v : View) :
    prefixes fan none ∧ ¬route v fan noneGiven none := by
  constructor
  · intro n
    refine ⟨fun i => if i = 0 then none else some (n-i),by simp,?_,?_⟩
    · intro i h
      cases i <;> simp [fan] <;> omega
    intro i j t k
    cases i <;> cases j <;> simp <;> omega
  have z : ∀ n, Acc (lower fan) (some n) := by
    intro n
    induction n with
    | zero =>
      constructor
      intro x k
      cases x <;> simp [lower,fan] at k
    | succ n ih =>
      constructor
      intro x k
      cases x with
      | none => exact False.elim k
      | some j =>
        have e : n = j := Nat.succ.inj k
        exact e ▸ ih
  have k : Acc (lower fan) none := by
    constructor
    intro x l
    cases x
    · exact False.elim l
    exact z _
  rintro (⟨_,_,h⟩|⟨_,d⟩)
  · exact h
  exact obstruction.mpr (.inr d) k

theorem order_required (a : Nat → Prop) (b : Nat → Nat → Prop) (v : View) :
    route v (admit v Reconstruction.next a b) noneGiven 0 ↔
      v ≠ finite ∧ ∀ i, a (i+1) ∧ (v ≠ recite → b i (i+1)) := by
  constructor
  · rintro (⟨_,_,h⟩|⟨k,f,⟨s,t⟩,_⟩)
    · exact h.elim
    have all : ∀ i, f i = i := by
      intro i
      induction i with
      | zero => exact s
      | succ n ih => exact (show f (n+1) = f n+1 from (t n).1).trans (congrArg Nat.succ ih)
    refine ⟨k,fun i => ?_⟩
    have r := (t i).2
    rwa [all,all] at r
  rintro ⟨k,l⟩
  exact .inr ⟨k,id,⟨rfl,fun i => ⟨rfl,l i⟩⟩,fun _ _ t => Nat.ne_of_lt t⟩

theorem coherent {n : X → X → Prop} {x : X} (s : single n) :
    prefixes n x ↔ regress n x := by
  constructor
  · intro h
    let f (m : Nat) := Classical.choose (h m)
    have k (m : Nat) := Classical.choose_spec (h m)
    have root (m : Nat) : f m 0 = x := (k m).1
    have step (m i : Nat) (u : i < m) : n (f m i) (f m (i+1)) := (k m).2.1 _ u
    have eq : ∀ i m j, i ≤ m → i ≤ j → f m i = f j i := by
      intro i
      induction i with
      | zero => exact fun m j _ _ => (root m).trans (root j).symm
      | succ i ih =>
        intro m j p q
        have l := step m i (by omega)
        rw [ih m j (by omega) (by omega)] at l
        exact s _ _ _ l (step j i (by omega))
    refine ⟨fun i => f i i,⟨root 0,fun i => ?_⟩,fun i j t => ?_⟩
    · dsimp only; rw [eq i i (i+1) (by omega) (by omega)]
      exact step _ _ (by omega)
    · dsimp only; rw [eq i i j (by omega) (by omega)]
      exact (k j).2.2 i j t (by omega)
  rintro ⟨f,⟨u,w⟩,d⟩ m
  exact ⟨f,u,fun i _ => w i,fun i j t _ => d i j t⟩

def another (x y : Option Claim) :=
  (x = some pores ∧ (y = some emanations ∨ y = none)) ∨
    (x = some emanations ∧ y = some pores)

theorem mixed (v : View) :
    route v another (· = none) (some pores) ∧
    ¬grounded another (· = none) (some pores) ∧ leaf another none :=
  ⟨.inl ⟨none,.step .here (.inl ⟨rfl,.inr rfl⟩),rfl⟩,
    failure_iff.mpr (.inr (.inl ⟨_,some emanations,.here,.inl ⟨rfl,.inl rfl⟩,
      .step .here (.inr ⟨rfl,rfl⟩)⟩)),by simp [leaf,another]⟩
end Comparison

end Philosophy.Arguments.SkepticalTrilemma
end
