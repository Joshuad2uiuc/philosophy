module

public import Philosophy.Arguments.InformativeIdentity.Reconstruction

/-!
# Frege — Informative identity

Does the evidence entail that the observer lacks any belief of this object that it has the
indicated property?
-/

@[expose] public section
namespace Philosophy.Arguments.InformativeIdentity

namespace Comparison

open Reconstruction

variable {G K : Type}

/-- Under the supplied partition of guises, records constrain a
    verdict at the level at which the speaker links them. -/
def excludes (key : G → K) (withheld allowed : G → Prop) :=
  ∀ a : K → Prop, (∀ g, withheld g → ¬ a (key g)) →
    ¬∃ g, allowed g ∧ a (key g)

theorem coverage (key : G → K) (withheld allowed : G → Prop) :
    excludes key withheld allowed ↔
      ∀ g, allowed g → ∃ h, withheld h ∧ key h = key g := by
  constructor
  · intro all g ag
    apply Classical.byContradiction
    intro miss
    exact all (fun k => k = key g) (fun h wh e => miss ⟨h,wh,e⟩) ⟨g,ag,rfl⟩
  · rintro cover a h ⟨g,k,v⟩
    obtain ⟨w,f,e⟩ := cover g k
    exact h w f (e.symm ▸ v)

inductive Attitude where
  | yes | no | suspend
  deriving DecidableEq
open Attitude

structure Report where
  first : Option Attitude
  second : Option Attitude
  linked : Bool := false
  solo : Bool := false
  about : Bool := true
  vivid : Bool := true

def fit (x : Option Attitude) (a : Attitude) := x.isNone || x == some a
def values := [yes,no,suspend]

inductive Reading where
  | indexed | broad | representative
open Reading

def licenses (r : Reading) (e : Report) (other : Bool) :=
  (!other || !e.solo) && match r with
    | indexed => !other
    | broad => true
    | representative => e.about && e.vivid

def fits (e : Report) (a b : Attitude) :=
  fit e.first a && fit e.second b && (!e.linked || a == b)

def negative (r : Reading) (e : Report) :=
  values.all fun a => values.all fun b =>
    !fits e a b || (!(licenses r e false && a == yes) &&
                     !(licenses r e true && b == yes))

def venus : Report := ⟨some suspend,some yes,false,false,true,true⟩
def silent : Report := {venus with second := some suspend}
def record : Report := {venus with second := none}
def aligned : Report := {record with linked := true}
def beach : Report := {venus with first := some no}
def spy : Report := {first := some yes, second := none, solo := true, about := false}
def threshold : Report := {spy with about := true, vivid := false}
def informed : Report := {threshold with vivid := true}

def scope (r : Reading) :=
  [venus,silent,record,aligned,beach,spy,threshold,informed].map (negative r)

theorem initial :
    scope indexed = [true,true,true,true,true,false,false,false] ∧
    scope broad = [false,true,false,true,false,false,false,false] := by decide

theorem restricted :
    scope representative = [false,true,false,true,false,true,true,false] := by decide

theorem examples :
    fits venus suspend yes = true ∧ fits silent suspend suspend = true ∧
    fits record suspend yes = true ∧ fits record suspend suspend = true ∧
    fits aligned suspend suspend = true ∧ fits beach no yes = true ∧
    fits spy yes suspend = true ∧ fits threshold yes suspend = true ∧
    fits informed yes suspend = true := by decide

def attributes (allowed : Bool → Prop) (stance : Bool → Attitude) :=
  ∃ i, allowed i ∧ stance i = yes

def changing (v i : Bool) : Prop := i = false ∨ v = true
def ralph (i : Bool) := if i then yes else no

theorem borderline :
    (∀ v, changing v false) ∧
    ¬(∀ v, attributes (changing v) ralph) ∧
    ¬(∀ v, ¬attributes (changing v) ralph) := by
  refine ⟨fun _ => Or.inl rfl,?_,fun h => h true ⟨true,Or.inr rfl,rfl⟩⟩
  intro h
  obtain ⟨i,a,e⟩ := h false
  cases i <;> simp_all [ralph,changing]

theorem crossing :
    (∀ v : Bool, attributes (fun i => i = v) (fun _ => yes)) ∧
    ¬(∃ i : Bool, ∀ v : Bool, i = v ∧ (fun _ : Bool => yes) i = yes) := by
  refine ⟨fun v => ⟨v,rfl,rfl⟩,?_⟩
  rintro ⟨i,h⟩
  exact Bool.false_ne_true ((h false).1.symm.trans (h true).1)

theorem nested {X I : Type} (allow : I → X → Prop) (accept : X → Prop)
    (least : I) (subsumed : ∀ i x, allow least x → allow i x) :
    (∀ i, ∃ x, allow i x ∧ accept x) ↔
    ∃ x, (∀ i, allow i x) ∧ accept x := by
  constructor
  · intro h
    obtain ⟨x,a,e⟩ := h least
    exact ⟨x,fun i => subsumed i x a, e⟩
  · rintro ⟨x,a,e⟩ i
    exact ⟨x,a i,e⟩

theorem return_to_venus :
    ¬accepts sunlight prior (lit Mode.evening) ∧
    direct sunlight actual prior (render actual (lit Mode.evening)) ∧
    negative representative venus = false :=
  ⟨venus_test.2.2.2.2.1,venus_test.2.2.2.2.2.1,rfl⟩

theorem withhold (r : Reading) :
    negative r venus = negative r beach ∧
    negative r record = negative r {record with first := some no} ∧
    negative r aligned = negative r {aligned with first := some no} := by
  cases r <;> decide

end Comparison

end Philosophy.Arguments.InformativeIdentity
end
