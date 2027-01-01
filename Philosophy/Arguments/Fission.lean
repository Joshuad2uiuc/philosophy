module

public import Philosophy.Arguments.Fission.Readings
public import Philosophy.Arguments.Fission.Comparison
import Philosophy.Logic.Paths

/-!
# Parfit — Personal identity and fission

Use direct execution for one link and a forward chain of individual executions for the
continuity at issue. Keep one assignable policy for the relevant siblings.
-/

@[expose] public section
namespace Philosophy.Arguments.Fission

namespace Revision
open Comparison

variable {B : Type}
structure History (B : Type) where
  time : B → Nat
  assignments : B → List Report
  uses : B → B → Report → Prop

abbrev Rule := List Report → Bool
def edge (r : Rule) (h : History B) (x y : B) :=
  h.time x < h.time y ∧ r (h.assignments x) = true ∧
    ∃ a ∈ h.assignments x, h.uses x y a

inductive Path (s : B → B → Prop) : B → B → Prop
| link {x y} (h : s x y) : Path s x y
| next {x y z} (p : Path s x y) (h : s y z) : Path s x z

abbrev forward (h : History B) := Path (edge direct h)
def undirected (h : History B) := Path (fun x y => edge direct h x y ∨ edge direct h y x)

theorem time (r : Rule) (h : History B) {x y : B} (p : Path (edge r h) x y) :
    h.time x < h.time y := by
  induction p with
  | link a => exact a.1
  | next _ a ih => exact Nat.lt_trans ih a.1

theorem adjacent (h : History B) {x y : B} (step : h.time y = h.time x + 1) :
    forward h x y ↔ edge direct h x y := by
  constructor
  · intro p
    cases p with
    | link a => exact a
    | next p a => have := time _ _ p; have := a.1; omega
  · exact Path.link

theorem local_criterion (h : History B) (x y : B) :
    edge direct h x y ↔ h.time x < h.time y ∧
      ((∃ p : Bool → Nat, ∀ a ∈ h.assignments x, p a.mark = a.task) ∧
      ∀ a ∈ h.assignments x, a.task = a.action ∧ a.inherited = true ∧ a.actedOn = true) ∧
      ∃ a ∈ h.assignments x, h.uses x y a := by
  rw [edge,exact_test]

theorem results :
    tests direct = [true,false,true,true,false,false,false,true] ∧
    tests own = [true,false,false,false,false,false,false,true] := ⟨inherited,personal⟩

inductive Person where | a | b | c deriving DecidableEq
open Person
def exchange : History Person :=
  ⟨fun u => match u with | a => 0 | b => 1 | c => 2,
   fun u => match u with | a => [keep] | b => [change] | c => [],
   fun u v r => (u = a ∧ v = b ∧ r = keep) ∨ (u = b ∧ v = c ∧ r = change)⟩
def fusion : History Person :=
  ⟨fun u => match u with | a => 0 | b => 2 | c => 1,
   fun u => match u with | a => [keep] | b => [] | c => [change],
   fun u v r => (u = a ∧ v = b ∧ r = keep) ∨ (u = c ∧ v = b ∧ r = change)⟩

theorem endpoints (r : Rule) : ¬ edge r exchange a c ∧ ¬ edge r fusion a c := by
  simp [edge,exchange,fusion]

theorem first_only :
    forward exchange a c ∧ ¬ forward fusion a c ∧
    undirected fusion a c ∧ ¬ edge direct exchange a c := by
  have ab : edge direct exchange a b := ⟨by decide,rfl,keep,by simp [exchange],.inl ⟨rfl,rfl,rfl⟩⟩
  have bc : edge direct exchange b c := ⟨by decide,rfl,change,by simp [exchange],.inr ⟨rfl,rfl,rfl⟩⟩
  have left : edge direct fusion a b := ⟨by decide,rfl,keep,by simp [fusion],.inl ⟨rfl,rfl,rfl⟩⟩
  have right : edge direct fusion c b := ⟨by decide,rfl,change,by simp [fusion],.inr ⟨rfl,rfl,rfl⟩⟩
  exact ⟨.next (.link ab) bc,fun h => (endpoints direct).2 ((adjacent fusion rfl).mp h),
    .next (.link (.inl left)) (.inr right),(endpoints direct).1⟩

theorem direct_parents (r : Rule) (h : History B) {x y : B} (p : Path (edge r h) x y) :
    ∃ z, edge r h z y := by
  cases p with
  | link e => exact ⟨_,e⟩
  | next _ e => exact ⟨_,e⟩

theorem unrelated (r : Rule) : ¬ Path (edge r fusion) a c := by
  intro h
  obtain ⟨_,p⟩ := direct_parents _ _ h
  simp [edge,fusion] at p

theorem through {s : B → B → Prop} {x y z : B}
    (left : Path s x y) (right : Path s y z) : Path s x z := by
  induction right with
  | link e => exact .next left e
  | next _ e ih => exact .next ih e

-- Compare checking every sibling with requiring the one execution in question.
def particular (h : History B) (x y : B) :=
  h.time x < h.time y ∧ coherent (h.assignments x) = true ∧
    ∃ r ∈ h.assignments x, h.uses x y r ∧ outcome r = true ∧ response r = true

theorem promote (h : History B) {x y : B} (e : edge direct h x y) :
    particular h x y := by
  obtain ⟨t,s,r,hr,u⟩ := e
  rw [direct,Bool.and_eq_true,List.all_eq_true] at s
  exact ⟨t,s.1,r,hr,u,by simpa using s.2 r hr⟩

theorem extend_path (h : History B) {x y : B} (p : forward h x y) :
    Path (particular h) x y :=
  (Logic.Paths.nonempty Path.rec).mpr
    (Relation.TransGen.mono (fun _ _ e => promote h e) x y ((Logic.Paths.nonempty Path.rec).mp p))

def linkAt (rs : List Report) (r : Report) :=
  coherent rs = true ∧ outcome r = true ∧ response r = true

theorem together (rs : List Report) :
    direct rs = true ↔ ∀ r ∈ rs, linkAt rs r := by
  simp [direct,linkAt]
  constructor
  · exact fun h r hr => ⟨h.1,h.2 _ hr⟩
  · intro h
    refine ⟨?_,fun r hr => (h _ hr).2⟩
    cases rs with
    | nil => rfl
    | cons r rs => exact (h r (by simp)).1

theorem only_one (r : Report) :
    direct [r] = true ↔ linkAt [r] r := by simp [together]

inductive Kin where | origin | left | right | last deriving DecidableEq
open Kin
def branch (distinct : Bool) : History Kin :=
  let turn := {change with mark := distinct, actedOn := false, action := 0}
  ⟨fun x => match x with | origin => 0 | last => 2 | _ => 1,
   fun x => match x with | origin => [keep,turn] | left => [keep] | _ => [],
   fun x y r => (x = origin ∧ y = left ∧ r = keep) ∨
     (x = origin ∧ y = right ∧ r = turn) ∨ (x = left ∧ y = last ∧ r = keep)⟩

theorem split :
    Path (particular (branch true)) origin last ∧ ¬ forward (branch true) origin last ∧
    ¬ particular (branch true) origin right ∧
    ¬ Path (particular (branch false)) origin last := by
  have start {s : Kin → Kin → Prop} {x y : Kin} (p : Path s x y) : ∃ z, s x z := by
    induction p with
    | link h => exact ⟨_,h⟩
    | next _ _ ih => exact ih
  have first : particular (branch true) origin left :=
    ⟨by decide,rfl,keep,by simp [branch],.inl ⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  have second : particular (branch true) left last :=
    ⟨by decide,rfl,keep,by simp [branch],.inr (.inr ⟨rfl,rfl,rfl⟩),rfl,rfl⟩
  refine ⟨.next (.link first) second,?_,?_,?_⟩
  · intro h; obtain ⟨_,e⟩ := start h
    exact Bool.noConfusion (show false = true from e.2.1)
  · rintro ⟨_,_,r,_,u,_,q⟩
    simp [branch] at u
    subst r
    exact Bool.noConfusion (show false = true from q)
  · intro h; obtain ⟨_,e⟩ := start h
    exact Bool.noConfusion (show false = true from e.2.1)

def peers : History Person := {fusion with time := fun u => if u = b then 1 else 0}
theorem retest :
    Path (particular exchange) a c ∧ ¬ Path (particular fusion) a c ∧
    particular peers a b ∧ particular peers c b ∧ ¬ Path (particular peers) a c := by
  have absent (h : History Person) (u : h.uses = fusion.uses) :
      ∀ x, ¬ particular h x c := by
    rintro x ⟨_,_,_,_,use,_,_⟩
    rw [u] at use
    simp [fusion] at use
  have reject (h : History Person) (u : h.uses = fusion.uses) :
      ¬ Path (particular h) a c := by
    intro p
    cases p with
    | link e => exact absent h u _ e
    | next _ e => exact absent h u _ e
  exact ⟨extend_path _ first_only.1,reject _ rfl,
    ⟨by decide,rfl,keep,by simp [peers,fusion],.inl ⟨rfl,rfl,rfl⟩,rfl,rfl⟩,
    ⟨by decide,rfl,change,by simp [peers,fusion],.inr ⟨rfl,rfl,rfl⟩,rfl,rfl⟩,reject _ rfl⟩

end Revision

end Philosophy.Arguments.Fission
end
