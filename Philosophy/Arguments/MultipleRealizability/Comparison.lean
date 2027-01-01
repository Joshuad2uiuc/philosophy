module

public import Philosophy.Arguments.MultipleRealizability.Reconstruction

/-!
# Putnam — Multiple realizability

Does this common psychological type defeat the demand for a single physical type across
species?
-/

@[expose] public section
namespace Philosophy.Arguments.MultipleRealizability

namespace Comparison

open Reconstruction
variable {X K Power : Type}

-- The test concerns possible physical correlates. It treats exact
-- agreement throughout the supplied domain as necessary for identity.
def universal {J : Type} (kinds : J → X → Prop) (allow : (X → Prop) → Prop) :=
  ∀ i, Correlate (kinds i) allow

theorem defeat {J : Type} (kinds : J → X → Prop) (i : J) (p : X → Prop)
    (allow : (X → Prop) → Prop) (same : ∀ x, p x ↔ kinds i x)
    (bad : ¬ Correlate p allow) : ¬ universal kinds allow := by
  intro all
  obtain ⟨f,h,l⟩ := all i
  exact bad ⟨f,h,fun x => (same x).trans (l x)⟩

theorem frozen :
    ¬ Correlate Pain (atoms fine) ∧ Correlate Pain (unions fine) ∧
    Correlate Pain threshold ∧ ¬ Correlate Pain (unions Physical.wire) :=
  ⟨multiple_realization.2.2.2.2.1,multiple_realization.2.2.2.2.2.2,
    common_magnitude.2.2.1,common_magnitude.2.2.2⟩

def share (p : X → Prop) (has : X → Power → Prop) (i : Power) :=
  ∀ x, p x → has x i

def matchSet (p : X → Prop) (has : X → Power → Prop) :=
  ∃ group : Power → Prop, (∃ i, group i) ∧ ∀ x, p x ↔ ∀ i, group i → has x i

theorem intersection (p : X → Prop) (has : X → Power → Prop) :
    matchSet p has ↔
    (∃ i, share p has i) ∧ ∀ x, (∀ i, share p has i → has x i) → p x := by
  constructor
  · rintro ⟨group,⟨i,g⟩,e⟩
    have k (j) (h : group j) : share p has j := fun x a => (e x).mp a j h
    exact ⟨⟨i,k i g⟩,fun x t => (e x).mpr (fun j h => t j (k j h))⟩
  · rintro ⟨e,l⟩
    exact ⟨share p has,e,fun x => ⟨fun h _ i => i x h,l x⟩⟩

inductive State | A | B | C | D deriving DecidableEq
open State
def pain (x : State) := x = A ∨ x = B
def common : State → State | B => A | x => x
def crossed : State → State | C => A | x => x
def blank (_ _ : State) := False
def leak (x _ : State) := x ≠ D
def joint (x i : State) := if i = C then x ≠ C else x ≠ D
def one (x _ : State) := pain x
def separate (x i : State) := (x = A ∨ x = B) ∧ x = i

structure Inventory where
  cell : State → State := id
  broad : State → State := id
  power : State → State → Prop := blank

inductive Rule | named | lists | causal
open Rule

def admitted (r : Rule) (m : Inventory) (f : State → Prop) :=
  (atoms m.cell f ∨ atoms m.broad f) ∨
  (unions m.cell f ∧ (r = lists ∨ (r = causal ∧ matchSet f m.power)))

def blocked (r : Rule) (m : Inventory) := ¬ Correlate pain (admitted r m)

theorem criterion (r : Rule) (m : Inventory) :
    Correlate pain (admitted r m) ↔
    (Correlate pain (atoms m.cell) ∨ Correlate pain (atoms m.broad)) ∨
    (Homogeneous pain m.cell ∧ (r = lists ∨ (r = causal ∧ matchSet pain m.power))) := by
  constructor
  · rintro ⟨f,((l|h)|⟨e,g⟩),s⟩
    · exact Or.inl (Or.inl ⟨f,l,s⟩)
    · exact Or.inl (Or.inr ⟨f,h,s⟩)
    · have eq := funext fun x => propext (s x)
      subst f
      exact Or.inr ⟨(disjunction_iff _ _).mp ⟨_,e,s⟩,g⟩
  · rintro ((⟨f,l,s⟩|⟨f,h,s⟩)|⟨e,g⟩)
    · exact ⟨f,Or.inl (Or.inl l),s⟩
    · exact ⟨f,Or.inl (Or.inr h),s⟩
    · obtain ⟨f,l,s⟩ := (disjunction_iff _ _).mpr e
      have eq := funext fun x => propext (s x)
      subst f
      exact ⟨_,Or.inr ⟨l,g⟩,s⟩

theorem independent (r : Rule) :
    ¬ blocked r { cell := common } ∧ ¬ blocked r { broad := common } ∧
    blocked r { cell := crossed } := by
  have k : Correlate pain (atoms common) := by
    refine ⟨pain,⟨A,?_⟩,fun _ => Iff.rfl⟩
    intro x
    cases x <;> simp [pain,common]
  refine ⟨fun h => h ((criterion ..).mpr (Or.inl (Or.inl k))),
    fun h => h ((criterion ..).mpr (Or.inl (Or.inr k))),?_⟩
  intro bad
  have e : pain A := Or.inl rfl
  have quiet : ¬ pain C := by simp [pain]
  rcases (criterion ..).mp bad with ((c|c)|c)
  · exact quiet (((single_iff _ e).mp c).1 A C rfl e)
  · have t := ((single_iff _ e).mp c).2 B (Or.inr rfl)
    cases t
  · exact quiet (c.1 A C rfl e)

theorem fine_cells (r : Rule) (p : State → State → Prop) :
    blocked r { power := p } ↔ ¬ (r = lists ∨ (r = causal ∧ matchSet pain p)) := by
  have bad : ¬ Correlate pain (atoms id) := by
    intro k
    have eq := ((single_iff id (p := pain) (a := A) (Or.inl rfl)).mp k).2 B (Or.inr rfl)
    cases eq
  have h : Homogeneous pain id := fun x y e g => (show x = y from e) ▸ g
  simp only [blocked,criterion,bad,h,false_or,true_and]

theorem simple (p : State → State → Prop) :
    blocked named { power := p } ∧ ¬ blocked lists { power := p } := by
  simp [fine_cells]

theorem power_cases :
    ¬ matchSet pain separate ∧ ¬ matchSet pain leak ∧
    matchSet pain joint ∧ matchSet pain one ∧ ¬ matchSet pain Eq := by
  have dis (p : State → State → Prop)
      (split : ∀ i, p A i → p B i → False) : ¬ matchSet pain p := by
    intro m
    obtain ⟨i,k⟩ := ((intersection ..).mp m).1
    exact split i (k A (Or.inl rfl)) (k B (Or.inr rfl))
  refine ⟨dis _ (fun _ a b => State.noConfusion (a.2.trans b.2.symm)),?_,?_,?_,
    dis _ (fun _ a b => State.noConfusion (a.trans b.symm))⟩
  · intro m
    have u := ((intersection ..).mp m).2 C (fun _ _ => by simp [leak])
    simp [pain] at u
  · refine ⟨fun _ => True,⟨A,trivial⟩,?_⟩
    intro x
    constructor
    · rintro (rfl|rfl) i _ <;> simp [joint] <;> split <;> simp
    · intro h
      have c := h C trivial
      have d := h D trivial
      cases x <;> simp_all [pain,joint]
  · exact ⟨fun _ => True,⟨A,trivial⟩,fun _ =>
      ⟨fun h _ _ => h,fun h => h A trivial⟩⟩

theorem causal_cases :
    blocked causal { power := separate } ∧ blocked causal { power := leak } ∧
    ¬ blocked causal { power := joint } ∧ ¬ blocked causal { power := one } ∧
    blocked causal { power := Eq } := by
  obtain ⟨a,b,c,d,e⟩ := power_cases
  simp [fine_cells,a,b,c,d,e]

def lawCase : Inventory := { power := Eq }

-- Each particular state i has just its own effect i. The effect inventory
-- has the same classes. The proposed law relates admitted kinds at both ends.
def strictBridge (r : Rule) :=
  ∃ p q, admitted r lawCase p ∧ admitted r lawCase q ∧
    (∀ x, pain x ↔ p x) ∧ (∀ y, pain y ↔ q y) ∧
    ∀ x y, p x → lawCase.power x y → q y

theorem network :
    (∀ x, ∃ y, lawCase.power x y ∧ ∀ z, lawCase.power x z → z = y) ∧
    (∀ r, strictBridge r ↔ r = lists) ∧
    (∀ r, blocked r lawCase → ¬ strictBridge r) := by
  have block (r) (b : blocked r lawCase) : ¬ strictBridge r :=
    fun ⟨p,_,h,_,e,_⟩ => b ⟨p,h,e⟩
  refine ⟨fun x => ⟨x,rfl,fun _ e => Eq.symm e⟩,?_,block⟩
  intro r
  constructor
  · intro h
    cases r with
    | named => exact (block _ (simple _).1 h).elim
    | causal => exact (block _ causal_cases.2.2.2.2 h).elim
    | lists => rfl
  · rintro rfl
    have a : admitted lists lawCase pain :=
      Or.inr ⟨⟨pain,fun _ => Iff.rfl⟩,Or.inl rfl⟩
    exact ⟨_,_,a,a,fun _ => Iff.rfl,fun _ => Iff.rfl,fun x y h e => (show x = y from e) ▸ h⟩

def evenCase (n : Nat) := ∃ i : Nat, n = i+i
def finiteNames (p : Nat → Prop) :=
  ∃ xs : List Nat, ∀ x, p x ↔ x ∈ xs

theorem infinite :
    Correlate evenCase (unions id) ∧
    matchSet evenCase (fun n (_ : Unit) => n % 2 = 0) ∧
    ¬ Correlate evenCase finiteNames ∧
    Correlate evenCase (atoms (fun n => n % 2)) := by
  have eq (n) : evenCase n ↔ n % 2 = 0 := by
    unfold evenCase
    constructor
    · rintro ⟨i,rfl⟩
      omega
    · exact fun h => ⟨n/2,by omega⟩
  have cap (xs : List Nat) : ∀ n, n ∈ xs → n ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro n h
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl|k
      · omega
      · have z := ih _ k
        omega
  refine ⟨⟨_,⟨evenCase,fun _ => Iff.rfl⟩,fun _ => Iff.rfl⟩,
    ⟨fun _ => True,⟨(),trivial⟩,fun n =>
      ⟨fun h _ _ => (eq n).mp h,fun h => (eq n).mpr (h () trivial)⟩⟩,
    ?_,⟨_,⟨0,eq⟩,fun _ => Iff.rfl⟩⟩
  rintro ⟨f,⟨xs,h⟩,l⟩
  have tooFar := cap xs _ ((h _).mp ((l _).mp ⟨xs.sum+1,rfl⟩))
  omega

end Comparison

end Philosophy.Arguments.MultipleRealizability
end
