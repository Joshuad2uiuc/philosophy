module

public import Philosophy.Arguments.OpenQuestion.Readings
public import Philosophy.Arguments.OpenQuestion.Comparison

/-!
# Moore — The open question argument

A reviewed objection can supply provisional evidence while it has a surviving basis. Clarifying
a mistake can reach across reports.
-/

@[expose] public section
namespace Philosophy.Arguments.OpenQuestion

namespace Revision
open Comparison

open Reconstruction Mode Goal Status
def file : Log := (1,checked,challenge) :: (0,answered,challenge) :: recent
def entries : Evidence := audit checked challenge (audit answered challenge shared)

theorem inherited :
    updated meaning proposal shared file ∧ reject established meaning proposal entries = false ∧
    value reports challenge proposal = true ∧ challenge.judgment = false :=
  ⟨.inr ⟨1,checked,challenge,rfl,rfl,rfl,by decide⟩,rfl,(substitute _).1,rfl⟩

inductive Basis where
  | cause
  | direct
  | separateClause
  deriving DecidableEq
open Basis
abbrev Grounds := Nat → Basis → Prop
def admissible (g : Grounds) (failed : Basis → Prop) (id : Nat) :=
   ∃ b, g id b ∧ ¬failed b
def revised (g : Grounds) (failed : Basis → Prop)
    (purpose : Goal) (q : Test) (base : Evidence) (history : Log) :=
  reject scrutiny purpose q base = true ∨
  ∃ id r x, status history id = some (r,x) ∧ purpose = meaning ∧
    assess r = reflected ∧ value reports x q ≠ x.judgment ∧ admissible g failed id

def uses (second : Basis) : Grounds := fun id b => b = if id = 1 then second else cause
def correction : Basis → Prop := (· = cause)

theorem resolved :
    revised (uses direct) correction meaning proposal shared file ∧
    ¬revised (uses cause) correction meaning proposal shared file := by
  refine ⟨.inr ⟨1,_,_,rfl,rfl,rfl,by decide,direct,rfl,by simp [correction]⟩,?_⟩
  rintro (h|⟨i,_,_,_,_,_,_,b,u,c⟩)
  · exact Bool.noConfusion h
  · apply c
    simpa [uses,correction] using u

theorem return_case (g : Grounds) (f : Basis → Prop) (h : ∀ id, admissible g f id)
    (p : Goal) (q : Test) (e : Evidence) (l : Log) :
    revised g f p q e l ↔ updated p q e l := by simp [revised,updated,h]

def warrant (paths : Nat → List Basis → Prop) (id : Nat) (b : Basis) :=
  ∃ path, paths id path ∧ b ∈ path ∧ ∀ z ∈ path, ¬correction z

def supplied (other : Bool) (id : Nat) (path : List Basis) :=
  path = [cause,separateClause] ∨ (id = 1 ∧ other = true ∧ path = [direct,separateClause])

theorem multi (other : Bool) :
    revised (warrant (supplied other)) correction meaning proposal shared file ↔
    other = true := by
  constructor
  · rintro (k|⟨i,_,_,_,_,_,_,_,⟨path,u,_,e⟩,_⟩)
    · exact Bool.noConfusion k
    · rcases u with rfl|⟨_,a,_⟩
      · exact False.elim (e cause (by simp) rfl)
      · exact a
  · intro h
    exact .inr ⟨1,checked,challenge,rfl,rfl,rfl,by decide,direct,
      ⟨[direct,separateClause],.inr ⟨rfl,h,rfl⟩,by simp,by simp [correction]⟩,
      by simp [correction]⟩

theorem identity (g : Grounds) (f : Basis → Prop) (q : Test) (e : Evidence) (l : Log) :
    revised g f property q e l ↔ reject possible meaning q e = true := by
  simp [revised,modal_limit]

theorem cost (g : Grounds) (f : Basis → Prop) (q : Test) (e : Evidence) (l : Log) :
    revised g f meaning q e l → updated meaning q e l := by
  rintro (h|⟨i,r,x,a,b,c,d,_⟩)
  · exact .inl h
  · exact .inr ⟨i,r,x,a,b,c,d⟩

structure DesireCase where
  causePresent : Bool
  object : Bool
def actual (d : DesireCase) : Point := { challenge with required := d.object }
def mistaken (d : DesireCase) : Point := { challenge with required := d.causePresent }
theorem ambiguity :
    (∀ b, let d := DesireCase.mk true b
          mistaken d = challenge ∧ value reports (actual d) proposal = b ∧
          (actual d).judgment = false) ∧
    (∀ g f, revised g f meaning proposal (doubt world) file) :=
  ⟨fun b => ⟨rfl,by simp [(substitute _).1,actual,challenge],rfl⟩,
   fun _ _ => .inl rfl⟩
end Revision

end Philosophy.Arguments.OpenQuestion
end
