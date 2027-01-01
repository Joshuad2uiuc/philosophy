module

public import Std

/-!
# Aristotle — The function argument

If two people exercise reason excellently throughout life, must their lives go equally well?
-/

@[expose] public section
namespace Philosophy.Arguments.FunctionArgument

/-! NE I.7. Separate the elimination argument, the norm for performing
    a function, and a comparison of goods for the bearer. -/
namespace Reconstruction

inductive Kind where | plant | beast | human
inductive Mode where | nutrition | perception | reason
open Kind Mode

/-- An activity of the kind, excluded from the comparison kinds. -/
def Special {A : Type} (has : Kind → A → Prop) (a : A) : Prop :=
  has human a ∧ ¬has plant a ∧ ¬has beast a

/-- Only five entries matter to the equivalence. The other
    entries of the classification need no stipulated truth value. -/
theorem elimination (has : Kind → Mode → Prop) (grow : has plant nutrition)
    (feel : has beast perception) (think : has human reason)
    (lower : ¬has plant reason ∧ ¬has beast reason) (m : Mode) :
    Special has m ↔ m = reason := by
  cases m with
  | nutrition => exact ⟨fun h => (h.2.1 grow).elim,fun h => nomatch h⟩
  | perception => exact ⟨fun h => (h.2.2 feel).elim,fun h => nomatch h⟩
  | reason => exact ⟨fun _ => rfl,fun _ => ⟨think,lower⟩⟩

/-- If a kind can have a second distinctive activity, distinctiveness
    no longer picks out a unique function. -/
def addCraft (has : Kind → Mode → Prop) (k : Kind) : Option Mode → Prop
  | some m => has k m
  | none => k = human

theorem competing {has : Kind → Mode → Prop} (h : Special has reason) :
    Special (addCraft has) (some reason) ∧ Special (addCraft has) none ∧
    ¬ ∃ f, ∀ m, Special (addCraft has) m ↔ m = f := by
  have ex : Special (addCraft has) none :=
    ⟨rfl,fun e => Kind.noConfusion e, fun e => Kind.noConfusion e⟩
  refine ⟨h,ex,?_⟩
  rintro ⟨f,unique⟩
  have bad : some reason = none := ((unique (some reason)).mp h).trans
    ((unique none).mp ex).symm
  cases bad

/-! A period is a substantial phase of a life. The standard of excellence
    is supplied separately from the fact of engaging in an activity. -/
structure Record (L T : Type) where
  active : L → Mode → T → Prop
  standard : L → Mode → T → Prop

variable {L T : Type} {r : Record L T} {f : Mode}
def Well (r : Record L T) (f : Mode) (x : L) (t : T) :=
  r.active x f t ∧ r.standard x f t
def Complete (r : Record L T) (f : Mode) (x : L) := ∀ t, Well r f x t

/-- An expansion of the periods of excellent activity with no loss. -/
def Gain (r : Record L T) (f : Mode) (x y : L) :=
  (∀ t, Well r f y t → Well r f x t) ∧
  ∃ t, Well r f x t ∧ ¬Well r f y t

def Best (better : L → L → Prop) (feasible : L → Prop) (x : L) :=
  feasible x ∧ ∀ y, feasible y → ¬better y x

def Attainable (r : Record L T) (f : Mode) (feasible : L → Prop) :=
  ∃ x, feasible x ∧ Complete r f x

variable {S : L → Prop} {W : L → L → Prop} {x y : L}

theorem comparison (h : Complete r f x) :
    Gain r f x y ↔ ¬Complete r f y := by
  constructor
  · rintro ⟨_,t,_,missing⟩ k
    exact missing (k t)
  · intro k
    refine ⟨fun t _ => h t, ?_⟩
    exact Classical.byContradiction (fun no =>
      k (fun t => Classical.byContradiction (fun n => no ⟨t,h t,n⟩)))

theorem functional_best (ideal : Attainable r f S) :
    Best (Gain r f) S x ↔ S x ∧ Complete r f x := by
  obtain ⟨y,sy,full⟩ := ideal
  constructor
  · exact fun h => ⟨h.1, Classical.byContradiction
      (fun n => h.2 y sy ((comparison full).mpr n))⟩
  · rintro ⟨sx,hx⟩
    exact ⟨sx, fun _ _ ⟨_,t,_,n⟩ => n (hx t)⟩

/-- A normative bridge. It leaves open further rankings among lives
    with the same pattern of excellent activity. -/
def Promotes (r : Record L T) (f : Mode) (W : L → L → Prop) :=
  ∀ x y, Gain r f x y → W x y

/-- Across arbitrary feasible sets, preserving merely the necessity of
    functional maximality is already equivalent to this bridge. -/
theorem promotion_iff (ir : ∀ x, ¬W x x) :
    (∀ S x, Best W S x → Best (Gain r f) S x) ↔ Promotes r f W := by
  constructor
  · intro h a b gain
    apply Classical.byContradiction
    intro no
    let pair := fun z => z = a ∨ z = b
    have hb : Best W pair b := by
      refine ⟨.inr rfl,?_⟩
      rintro z (rfl|rfl)
      · exact no
      · exact ir _
    exact (h pair b hb).2 a (.inl rfl) gain
  · exact fun h _ b best => ⟨best.1, fun a sa g => best.2 a sa (h a b g)⟩

/-- The function is given. Its identity follows by elimination.
    Attainability and promotion then make excellent activity necessary. -/
theorem ergon (has : Kind → Mode → Prop) (grow : has plant nutrition)
    (feel : has beast perception) (think : has human reason)
    (lower : ¬has plant reason ∧ ¬has beast reason)
    (proper : Special has f) (ideal : Attainable r f S)
    (promote : Promotes r f W) (best : Best W S x) : Complete r reason x := by
  have same := (elimination has grow feel think lower f).mp proper
  rw [← same]
  exact ((functional_best ideal).mp ⟨best.1, fun y sy g =>
    best.2 y sy (promote y x g)⟩).2

/-- A separate test restricted to menus with a full life. Below the top,
    no welfare comparisons are needed. At the top, extra comparisons matter. -/
theorem complete_iff (ir : ∀ x, ¬W x x) :
    (∀ S, Attainable r f S → ∀ x, Best W S x ↔ S x ∧ Complete r f x) ↔
    (∀ a b, Complete r f a → ¬Complete r f b → W a b) ∧
    (∀ a b, Complete r f a → ¬W b a) := by
  constructor
  · intro h
    constructor
    · intro a b full partialLife
      let pair := fun z => z = a ∨ z = b
      apply Classical.byContradiction
      intro no
      apply partialLife
      apply ((h pair ⟨a,.inl rfl,full⟩ b).mp _).2
      refine ⟨.inr rfl,?_⟩
      rintro z (rfl|rfl)
      · exact no
      · exact ir _
    · intro a b full
      exact ((h (fun _ => True) ⟨a,True.intro,full⟩ a).mpr
        ⟨True.intro,full⟩).2 b True.intro
  · rintro ⟨dominate,top⟩ S ⟨a,sa,full⟩ b
    exact ⟨fun h => ⟨h.1, Classical.byContradiction
        (fun n => h.2 a sa (dominate a b full n))⟩,
      fun h => ⟨h.1, fun z _ => top b z h.2⟩⟩

namespace Lives

def repertoire : Kind → Mode → Prop
  | _, nutrition => True
  | plant, _ => False
  | _, perception => True
  | human, reason => True
  | beast, reason => False

inductive Life where | dormant | brief | steady | lucky
open Life
def history : Record Life Bool where
  active x _ _ := x ≠ dormant
  standard x _ t := x ≠ brief ∨ t = false

def free (_ : Life) := True
def ahead (v : Life → Nat) (a b : Life) := v b < v a
def merit : Life → Nat
  | dormant => 0 | brief => 1 | steady => 2 | lucky => 2
def bonus : Life → Nat
  | dormant => 0 | brief => 3 | steady => 4 | lucky => 5
def fortunate : Life → Nat
  | dormant => 0 | brief => 6 | steady => 4 | lucky => 5

theorem full (a : Life) :
    Complete history reason a ↔ a = steady ∨ a = lucky := by
  cases a <;> simp [Complete, Well, history]

theorem placement (a b : Life) :
    Gain history reason a b ↔ ahead merit a b := by
  cases a <;> cases b <;> simp [Gain, Well, history, ahead, merit]

theorem ideal : Attainable history reason free :=
  ⟨steady, True.intro, (full steady).mpr (.inl rfl)⟩

theorem example_ergon :
    Special repertoire reason ∧ Promotes history reason (ahead merit) ∧
    Best (ahead merit) free steady ∧ Complete history reason steady := by
  have proper : Special repertoire reason := ⟨True.intro, id, id⟩
  have promo : Promotes history reason (ahead merit) := fun a b => (placement a b).mp
  have best : Best (ahead merit) free steady := by
    refine ⟨True.intro, ?_⟩
    intro a _
    cases a <;> simp [ahead,merit]
  exact ⟨proper, promo, best, ergon repertoire True.intro True.intro True.intro
    ⟨id,id⟩ proper ideal promo best⟩

theorem possession :
    (∀ t, history.standard dormant reason t) ∧ ¬Complete history reason dormant ∧
    Well history reason brief false ∧ ¬Complete history reason brief := by
  simp [Complete, Well, history]

theorem breaks_tie :
    Promotes history reason (ahead bonus) ∧ Complete history reason steady ∧
    ¬Best (ahead bonus) free steady := by
  refine ⟨?_, example_ergon.2.2.2, fun h => h.2 lucky True.intro (by simp [ahead,bonus])⟩
  intro a b g
  have h := (placement a b).mp g
  cases a <;> cases b <;> simp_all [ahead, merit, bonus]

theorem reversal :
    Best (ahead fortunate) free brief ∧ ¬Complete history reason brief ∧
    ¬Promotes history reason (ahead fortunate) := by
  refine ⟨⟨True.intro, ?_⟩,possession.2.2.2, ?_⟩
  · intro a _
    cases a <;> simp [ahead,fortunate]
  · intro h
    have bad := h steady brief ((placement _ _).mpr (by simp [ahead,merit]))
    simp [ahead,fortunate] at bad

theorem unavailable :
    Best (ahead merit) (fun x => x = dormant ∨ x = brief) brief ∧
    ¬Complete history reason brief := by
  refine ⟨⟨.inr rfl, ?_⟩,possession.2.2.2⟩
  rintro a (rfl|rfl) <;> simp [ahead,merit]

end Lives
end Reconstruction

end Philosophy.Arguments.FunctionArgument
end
