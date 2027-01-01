module

public import Philosophy.Arguments.AnomalousMonism.Reconstruction

/-!
# Davidson — Anomalous monism

Does the named mental event m have an identifying physical description? One probe asks about
some interacting mental token.
-/

@[expose] public section
namespace Philosophy.Arguments.AnomalousMonism

namespace Comparison

open Reconstruction

variable {E D : Type}

def Covered (s : Model E D) (x y : E) :=
  ∃ a b, s.Strict a b ∧ s.fits a x ∧ s.fits b y ∧
    s.language a = .physical ∧ s.language b = .physical

theorem covered (s : Model E D) (i : s.Individuates) (x y : E)
    (h : Covered s x y) : s.Physical x ∧ s.Physical y := by
  obtain ⟨a,b,_,fx,fy,pa,pb⟩ := h
  exact ⟨i a x pa fx, i b y pb fy⟩

def Unique (f : E → E → Prop) (y : E) :=
  ∀ a b, f a y → f b y → a = b

def Complete (p : E → Prop) (f : E → E → Prop) (y : E) :=
  ∃ x, p x ∧ f x y

theorem closure (p : E → Prop) (f : E → E → Prop) {x y : E}
    (h : Complete p f y) (u : Unique f y) (m : f x y) : p x := by
  obtain ⟨z,hz,hf⟩ := h
  exact (u z x hf m) ▸ hz

theorem particular (p m : E → Prop) (f : E → E → Prop)
    (h : ∀ x y, m x → p y → f x y → Complete p f y)
    (u : ∃ x y, m x ∧ p y ∧ f x y ∧ Unique f y) : ∃ x, m x ∧ p x := by
  obtain ⟨x,y,hx,hy,hf,hu⟩ := u
  exact ⟨x,hx,closure p f (h x y hx hy hf) hu hf⟩

inductive Event where
  | one | two | alternate | left | right
  deriving DecidableEq
open Event

def full : Event → Event → Prop
  | one, left | alternate, left | two, right => True
  | _, _ => False

def named (x : Event) := x ≠ one
def thought (x : Event) := x = one ∨ x = two

theorem exception :
    (∀ x y, thought x → named y → full x y → Complete named full y) ∧
    (∀ x, thought x → ∃ y, named y ∧ full x y) ∧
    (∃ x y, thought x ∧ named y ∧ full x y ∧ Unique full y) ∧
    thought one ∧ named left ∧ full one left ∧ ¬named one := by
  refine ⟨?_,?_,⟨two,right,Or.inr rfl,by unfold named; decide, trivial,?_⟩,
    Or.inl rfl, by unfold named; decide,trivial,fun h => h rfl⟩
  · intro x y _ _ f
    cases y
    case left => exact ⟨alternate,by unfold named; decide,trivial⟩
    case right => exact ⟨two,by unfold named; decide,trivial⟩
    all_goals cases x <;> contradiction
  · intro x h
    rcases h with rfl | rfl
    · exact ⟨left, by unfold named; decide,trivial⟩
    · exact ⟨right, by unfold named; decide,trivial⟩
  · intro a b u v
    cases a <;> cases b <;> first | rfl | contradiction

structure Route where
  law : Bool
  determination : Bool
  broad : Bool

def laws : Route := ⟨true,false,false⟩
def causes : Route := ⟨false,true,false⟩
def both : Route := ⟨true,true,false⟩
def predication : Route := ⟨true,true,true⟩

structure Entry where
  forward : Bool := true
  cover : Option Idiom := none
  individual : Bool := true
  supplies : Bool := false
  enough : Bool := false

/-- The mental endpoint may have a physical description, a physical
    predicate, and may coincide with the determining cause. -/
structure Row where
  name : Bool
  kind : Bool
  same : Bool

def fits (r : Route) (e : Entry) (unique : Bool) (w : Row) : Bool :=
  (!w.name || w.kind) &&
  (!(r.law && e.cover == some .physical) || w.kind) &&
  (!(w.kind && e.individual) || w.name) &&
  (!(r.determination && e.forward && e.supplies && e.enough && unique) || w.same) &&
  (!(r.determination && e.forward && e.supplies && w.same) || w.name)

def goal (r : Route) (w : Row) := if r.broad then w.kind else w.name

def rows : List Row := [false,true].flatMap fun a =>
  [false,true].flatMap fun b => [false,true].map fun c => ⟨a,b,c⟩

def entails (r : Route) (e : Entry) (u : Bool) :=
  rows.all fun w => !fits r e u w || goal r w

def source : Entry := {cover := some .physical}
def effect : Entry := {source with forward := false}
def biological : Entry := {cover := some .other}
def coarse : Entry := {source with individual := false}
def complete : Entry := {supplies := true, enough := true}
def participant : Entry := {complete with enough := false}

theorem compatible (r : Route) (e : Entry) (u : Bool) :
    fits r e u ⟨true,true,e.forward && e.supplies && e.enough⟩ = true := by
  simp [fits]
  grind

def verdict (r : Route) :=
  (entails r source false, entails r effect false, entails r biological false,
   entails r coarse false, entails r complete true, entails r participant true)

theorem separate :
    verdict laws = (true,true,false,false,false,false) ∧
    verdict causes = (false,false,false,false,true,false) := by decide

def double (r : Route) (either : Bool) :=
  [false,true].all fun u => [false,true].all fun v =>
  rows.all fun a => rows.all fun b =>
    !(u || v) || !fits r complete u a || !fits r complete v b ||
    goal r a || (either && goal r b)

set_option maxRecDepth 4000
theorem separate_pair :
    double laws true = false ∧ double laws false = false ∧
    double causes true = true ∧ double causes false = false := by decide

theorem integrated :
    verdict both = (true,true,false,false,true,false) ∧
    verdict predication = (true,true,false,true,true,false) ∧
    double both true = true ∧ double both false = false ∧
    double predication true = true ∧ double predication false = false := by decide

def second : Entry := {complete with cover := some .physical}

/-- A is the unknown target. B has a strict physical cover. -/
def transfer (r : Route) (over : Bool) :=
  [false,true].all fun u => [false,true].all fun v =>
  rows.all fun a => rows.all fun b =>
    !(u || v) || (over && v) || !fits r complete u a ||
    !fits r second v b || (goal r a && goal r b)

theorem combination :
    transfer both false = false ∧ transfer both true = true ∧
    transfer laws true = false ∧ transfer causes true = false ∧
    fits both complete false ⟨false,false,false⟩ = true ∧
    fits both second true ⟨true,true,true⟩ = true ∧
    fits both second false ⟨true,true,false⟩ = true ∧
    fits both complete true ⟨true,true,true⟩ = true := by decide

theorem countermodels :
    fits both participant true ⟨false,false,false⟩ = true ∧
    fits both coarse false ⟨false,true,false⟩ = true ∧
    fits both biological false ⟨false,false,false⟩ = true ∧
    fits laws complete true ⟨false,false,false⟩ = true ∧
    fits causes source false ⟨false,false,false⟩ = true ∧
    fits causes effect false ⟨false,false,false⟩ = true := by decide

end Comparison

end Philosophy.Arguments.AnomalousMonism
end
