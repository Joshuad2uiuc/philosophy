module

public import Philosophy.Arguments.ExperienceMachine.Readings
public import Philosophy.Arguments.ExperienceMachine.Comparison

/-!
# Nozick — The experience machine

Infer a positive stable gap from departure under controlled wording when the perceived excess
loss of simulation does not exceed its familiarity advantage.
-/

@[expose] public section
namespace Philosophy.Arguments.ExperienceMachine

namespace Revision
open Comparison

open Comparison.Model
structure Risk where
  real : Nat
  simulated : Nat
def shift (a : Risk) : Int := (a.simulated : Int) - a.real
def even (a : Risk) := a.simulated = a.real
def worry (a : Risk) := a.simulated > a.real

abbrev Response := Choice → Risk → Int
def infers (m : Model) (readout : Response) (signal : Risk → Prop) :=
  ∀ x a, licensed m false x → signal a → 0 < readout x a → 0 < x.gap

def fixed : Response := fun x _ => next x

theorem initial (m : Model) :
    infers m fixed even ∧ infers m fixed worry ∧
    ∃ x, licensed m false x ∧ 0 < fixed x ⟨2,2⟩ ∧ 0 < fixed x ⟨2,3⟩ := by
  obtain ⟨x,h,_,a⟩ := clean m
  exact ⟨fun x _ t _ => switch m x t,fun x _ t _ => switch m x t,x,h,a,a⟩

theorem inherited :
    (infers inertia fixed even ∧ infers inertia fixed worry) ∧
    (infers framing fixed even ∧ infers framing fixed worry) :=
  ⟨⟨(initial _).1,(initial _).2.1⟩,(initial _).1,(initial _).2.1⟩

def perceived (x : Choice) (a : Risk) : Choice := {x with gap := x.gap + shift a}
def changed : Response := fun x a => next (perceived x a)

theorem preserve (m : Model) (d : Bool) (x : Choice) (a : Risk) :
    licensed m d (perceived x a) ↔ licensed m d x := Iff.rfl

theorem net (m : Model) (x : Choice) (a : Risk) (h : licensed m false x) :
    changed x a = x.gap + shift a - x.keepSim := by
  have k := h.2.2.2 (.inr rfl)
  simp [changed,next,perceived,k]

theorem boundary (a : Risk) (s : Nat) :
    (∀ x, licensed framing false x → x.keepSim = s →
      0 < changed x a → 0 < x.gap) ↔ shift a ≤ s := by
  constructor
  · intro t
    let x : Choice := ⟨0,0,s,0⟩
    have h : licensed framing false x := by simp [licensed,x]
    have k := t x h rfl
    rw [net _ _ _ h] at k
    simp [x] at k
    omega
  intro h x u v z
  rw [net _ _ _ u] at z
  omega

theorem counter : ∃ x a, licensed framing false x ∧ worry a ∧
    0 < x.keepSim ∧ 0 < changed x a ∧ x.gap < 0 :=
  ⟨⟨-1,1,1,0⟩,⟨2,5⟩,by simp [licensed],by unfold worry; decide,by decide,by decide,by decide⟩

theorem unchanged (x : Choice) (a : Risk) (h : even a) : perceived x a = x := by
  simp [perceived,shift,show a.simulated = a.real from h]

theorem revised :
    infers framing changed even ∧ ¬ infers framing changed worry := by
  constructor
  · intro x a h e k
    unfold changed at k
    rw [unchanged _ _ e] at k
    exact switch _ x h k
  intro r
  obtain ⟨x,a,h,k,_,u,v⟩ := counter
  exact Int.lt_asymm v (r x a h k u)

theorem original (m : Model) (d : Bool) (a : Risk) (h : even a) (u v : Bool) :
    (∀ x, first (perceived x a) = first x ∧ changed x a = next x) ∧
    ((∃ x, licensed m d x ∧ says u (first (perceived x a)) ∧ says v (changed x a)) ↔
      ∃ x, licensed m d x ∧ says u (first x) ∧ says v (next x)) := by
  simp [changed,unchanged _ _ h]

theorem disguise (m : Model) (d : Bool) (a : Risk) (x : Choice) (k : Nat)
    (h : licensed m d x) :
    ∃ b y, shift b = shift a + k ∧ y.gap = x.gap - k ∧
      licensed m d y ∧ perceived y b = perceived x a := by
  refine ⟨⟨a.real,a.simulated+k⟩,{x with gap := x.gap - k},?_,rfl,h,?_⟩
  · simp [shift]; omega
  simp [shift,perceived]; omega

theorem panel_unchanged (m : Model) (u v : Bool) (a : Risk) :
    cell m u v ↔ ∃ x, licensed m true x ∧
      says u (first (perceived x a)) ∧ says v (changed x a) := by
  constructor
  · rintro ⟨x,h,s,t⟩
    let y : Choice := {x with gap := x.gap - shift a}
    have eq : perceived y a = x := by simp [perceived,y]
    exact ⟨y,h,by rw [eq]; exact s,by rw [changed,eq]; exact t⟩
  rintro ⟨x,h,s,t⟩
  exact ⟨perceived x a,(preserve _ _ _ _).mpr h,s,t⟩

theorem changing_risk (r s w : Int) (a b : Risk) :
    (∃ d, first (perceived (costs d r s w) a) < 0 ∧
          0 < changed (costs d r s w) b) ↔
    r+s+2 ≤ w + shift b - shift a := by
  rw [← price]
  constructor
  · rintro ⟨d,h,t⟩
    refine ⟨d + shift a,h,?_⟩
    simp [changed,perceived,next,costs] at t ⊢
    omega
  rintro ⟨d,h,t⟩
  refine ⟨d - shift a,?_,?_⟩
  · simp [perceived,first,costs] at h ⊢
    omega
  simp [changed,perceived,next,costs] at t ⊢
  omega

theorem reversal (x : Choice) (a b : Risk) (h : licensed framing false x)
    (familiarSafer : shift b ≤ shift a) (stay : first (perceived x a) < 0) :
    ¬ 0 < changed x b := by
  rw [net _ _ _ h]
  have u := h.1
  have v := h.2.1
  simp [first,perceived] at stay
  omega

theorem nested (x : Choice) (a b : Risk) (h : licensed framing false x)
    (safer : shift b ≤ shift a) (leaves : 0 < changed x b) :
    0 < first (perceived x a) := by
  rw [net _ _ _ h] at leaves
  have u := h.1
  have v := h.2.1
  simp [first,perceived]
  omega

theorem residual :
    ∃ x a b, licensed framing false x ∧ shift b < shift a ∧
      0 < first (perceived x a) ∧ 0 < changed x b ∧ x.gap < 0 :=
  ⟨⟨-1,1,1,0⟩,⟨0,4⟩,⟨0,3⟩,by simp [licensed],by decide,by decide,by decide,by decide⟩

theorem warning :
    ∃ x a b, licensed framing false x ∧ shift a < shift b ∧
      first (perceived x a) < 0 ∧ 0 < changed x b ∧ x.gap < 0 :=
  ⟨⟨-2,1,1,0⟩,⟨0,0⟩,⟨0,4⟩,by simp [licensed],by decide,by decide,by decide,by decide⟩

def observedPair (u v : Bool) :=
  ∃ x a b, licensed framing false x ∧ shift b ≤ shift a ∧
    says u (first (perceived x a)) ∧ says v (changed x b)

theorem nesting_cell (u v : Bool) :
    observedPair u v ↔ cell inertia u v := by
  constructor
  · rintro ⟨x,a,b,h,e,k,z⟩
    rw [cell_law]
    refine ⟨(by intro c; cases c),fun _ vt => ?_⟩
    subst v
    have g := nested x a b h e z
    cases u
    · exact (Int.lt_asymm g k).elim
    rfl
  rintro ⟨x,h,p,q⟩
  have hw := h.2.2.2 (.inl (by intro t; cases t))
  have vld : licensed framing false x :=
    ⟨h.1,h.2.1,(by intro t; cases t),fun _ => hw⟩
  have e : even ⟨0,0⟩ := rfl
  exact ⟨x,_,_,vld,Int.le_refl _,by rw [unchanged _ _ e]; exact p,
    by rw [changed,unchanged _ _ e]; exact q⟩

theorem totals :
    ∀ k, panel framing 5 4 3 k → (3 > k → observedPair false true) → 5 < 2*k := by
  intro k p z
  have a := (bounds _ _ _ _ _).mp p
  have n : ¬ 3 > k := by
    intro h
    have f := (cell_law _ _ _).mp ((nesting_cell _ _).mp (z h))
    exact Bool.false_ne_true (f.2 rfl rfl)
  omega
end Revision

end Philosophy.Arguments.ExperienceMachine
end
