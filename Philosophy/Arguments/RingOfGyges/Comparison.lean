module

public import Philosophy.Arguments.RingOfGyges.Reconstruction

/-!
# Plato — The Ring of Gyges

Does the record exclude valuing justice as part of the agent’s own good?
-/

@[expose] public section
namespace Philosophy.Arguments.RingOfGyges

namespace Comparison

open Reconstruction

variable {A C : Type}

def consistent (veto : C → Prop) (endorses : A → C → Prop) (values : A → Prop) :=
  ∀ a c, values a → veto c → ¬endorses a c

def nobody (veto : C → Prop) (endorses : A → C → Prop) :=
  ∀ values, consistent veto endorses values → ∀ a, ¬values a

theorem coverage (veto : C → Prop) (endorses : A → C → Prop) :
    nobody veto endorses ↔ ∀ a, ∃ c, veto c ∧ endorses a c := by
  constructor
  · intro h a
    apply Classical.byContradiction
    intro u
    apply h (fun x => x = a) _ a rfl
    rintro x c rfl e p
    exact u ⟨c,e,p⟩
  · intro h v f a k
    obtain ⟨c,m,n⟩ := h a
    exact f a c k m n

theorem outweighed (g : Nat) (pos : 0 < g) :
    Best (lucrative false g 0) true ∧
    ∃ value : Nat, 0 < value ∧ value < 2*g := by
  refine ⟨(outward _ _ _ _).mpr ?_,1,by decide,by omega⟩
  simp

inductive Reason where
  | gain | safety
  deriving DecidableEq
open Reason
structure Act where
  motive : Reason
  serious : Bool
  stake : Rat

inductive Rule where
  | price | blanket | central
open Rule

def limits (r : Rule) (v : Rat) (c : Act) :=
  c.motive = gain ∧ match r with
  | price => c.stake < v
  | blanket => True
  | central => c.serious = true

abbrev Record := (Act → Prop) → Prop
def compatible (r : Rule) (e : Record) :=
  ∃ approve : Act → Prop, e approve ∧ ∃ v : Rat, 0 < v ∧
    ∀ c, approve c → ¬limits r v c

def excludes (r : Rule) (e : Record) := ¬ compatible r e

def throne : Act := ⟨gain,true,100⟩
def rescue : Act := ⟨safety,true,100⟩
def petty : Act := ⟨gain,false,100⟩

def noneKnown : Record := fun _ => True
def regret : Record := fun yes => ¬yes throne
def approves (c : Act) : Record := fun yes => yes c
def scoffs : Record := fun yes => ∃ c, c.motive = gain ∧ 0 < c.stake ∧ yes c
def allGains : Record := fun yes => ∀ k : Rat, 0 < k → yes ⟨gain,true,k⟩

theorem weaker (r : Rule) :
    ¬excludes r noneKnown ∧ ¬excludes r regret ∧ ¬excludes r (approves rescue) := by
  have h (e : Record) (u : e (fun c => c = rescue)) : ¬excludes r e := by
    intro n
    apply n
    refine ⟨_,u,1,by decide,?_⟩
    rintro _ rfl a
    cases a.1
  exact ⟨h _ trivial,h _ (fun z => by cases z),h _ rfl⟩

theorem single :
    ¬excludes price (approves throne) ∧ excludes blanket (approves throne) ∧
    excludes central (approves throne) := by
  refine ⟨fun h => h ⟨fun c => c = throne,rfl,1,by decide,?_⟩,?_,?_⟩
  · rintro _ rfl a
    exact (by decide +kernel : ¬(100:Rat) < 1) a.2
  · rintro ⟨_,h,v,_,k⟩
    exact k throne h ⟨rfl,trivial⟩
  · rintro ⟨_,h,v,_,k⟩
    exact k throne h ⟨rfl,rfl⟩

theorem defiance (r : Rule) : excludes r allGains := by
  rintro ⟨a,h,v,p,k⟩
  apply k _ (h (v/2) (by grind))
  cases r <;> simp [limits] <;> grind

theorem mild :
    ¬excludes price scoffs ∧ excludes blanket scoffs ∧ ¬excludes central scoffs := by
  have h : scoffs (fun c => c = petty) := ⟨petty,rfl,by decide +kernel,rfl⟩
  refine ⟨fun n => n ⟨_,h,1,by decide,?_⟩,?_,fun n => n ⟨_,h,1,by decide,?_⟩⟩
  · rintro _ rfl a
    exact (by decide +kernel : ¬(100:Rat) < 1) a.2
  · rintro ⟨_,⟨c,m,_,q⟩,_,_,k⟩
    exact k c q ⟨m,trivial⟩
  · rintro _ rfl a
    cases a.2

def paired (r : Rule) (l u : Record) := excludes r l ∧ excludes r u

theorem judgments :
    (∀ r, ¬paired r (approves throne) noneKnown) ∧
    ¬paired price (approves throne) (approves throne) ∧
    paired blanket (approves throne) (approves throne) ∧
    paired central (approves throne) (approves throne) ∧
    ¬paired price scoffs scoffs ∧ paired blanket scoffs scoffs ∧
    ¬paired central scoffs scoffs :=
  ⟨fun r h => (weaker r).1 h.2,fun h => single.1 h.1,⟨single.2.1,single.2.1⟩,
    ⟨single.2.2,single.2.2⟩,fun h => mild.1 h.1,⟨mild.2.1,mild.2.1⟩,fun h => mild.2.2 h.1⟩

theorem possible :
    (∃ a, allGains a ∧ approves throne a ∧ scoffs a) ∧
    (∃ a, regret a ∧ approves rescue a) :=
  ⟨⟨fun _ => True,fun _ _ => trivial,trivial,⟨throne,rfl,by decide +kernel,trivial⟩⟩,
    ⟨fun c => c = rescue,(fun h => by cases h),rfl⟩⟩

def shrinking (severity : Rat → Rat) :=
  ∃ value : Rat, 0 < value ∧ ∀ g : Rat, 0 < g → value * severity g < g

theorem changes :
    shrinking (fun g => g) ∧ ¬shrinking (fun _ => 1) := by
  constructor
  · refine ⟨1/2, by decide +kernel,?_⟩
    intro g p
    grind
  · rintro ⟨v,h,e⟩
    have := e v h
    grind

theorem conduct (r : Rule) :
    Best (lucrative false 100 1000) true ∧ Best (lucrative false 100 0) true ∧
    ¬paired r regret regret :=
  ⟨(outward _ _ _ _).mpr (by decide),(outward _ _ _ _).mpr (by decide),
    fun h => (weaker r).2.1 h.1⟩

end Comparison

end Philosophy.Arguments.RingOfGyges
end
