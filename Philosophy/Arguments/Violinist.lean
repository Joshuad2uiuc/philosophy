module

public import Philosophy.Arguments.Violinist.Readings
public import Philosophy.Arguments.Violinist.Comparison

/-!
# Thomson — The violinist

An agent charged with securing this right must ensure recovery. The job can be discharged
through an effective transfer.
-/

@[expose] public section
namespace Philosophy.Arguments.Violinist

namespace Revision
open Comparison

open Reconstruction Reading
structure Post where
  accepted : Bool
  covers : Bool
  title : Bool
  offered : Bool
  effective : Bool

def officer : Post := ⟨true,true,true,true,true⟩
def bystander : Post := {officer with accepted := false}
def dutyHere (p : Post) := p.accepted && p.covers && p.title
def successful (n : Nat) (a : Plan) := Saved (caseOf n false) a
def old (m : Reading) (_ : Post) :=
  ∀ a, Free m imposed 9 false a → successful 9 a

theorem inherited (m : Reading) :
    ¬old m officer ∧ ¬old m bystander ∧ Free m imposed 9 false release := by
  have h := (controls m).2.2.2.2.2.2.1
  have t : ¬successful 9 release := by simp [successful,Saved,release,stopAfter,caseOf]
  exact ⟨fun f => t (f release h),fun f => t (f release h),h⟩

structure Action where
  plan : Plan
  acceptedTransfer : Bool
def backup (p : Post) (a : Action) := p.effective && a.acceptedTransfer
def done (p : Post) (n : Nat) (a : Action) := Saved (caseOf n (backup p a)) a.plan
def allowed (m : Reading) (o : Origin) (p : Post) (n : Nat) (a : Action) :=
  (a.acceptedTransfer = true → p.offered = true) ∧
  Free m o n (backup p a) a.plan ∧ (dutyHere p = true → done p n a)
def secure (m : Reading) (p : Post) (n : Nat) :=
  ∀ a, allowed m imposed p n a → done p n a

theorem possible (m : Reading) (o : Origin) (p : Post) (n : Nat) :
    allowed m o p n ⟨stopAfter n,false⟩ :=
  ⟨by simp,(feasible m o n _).1,fun _ => (can_save _).2⟩

theorem exact_office (m : Reading) (p : Post) (n : Nat) (big : 1 < n) :
    secure m p n ↔ dutyHere p = true := by
  constructor
  · intro k
    cases h : dutyHere p with
    | true => rfl
    | false =>
      have f : allowed m imposed p n ⟨release,false⟩ := by
        refine ⟨by simp,?_,by simp [h]⟩
        rw [separation_test]
        right; left
        cases m <;> simp [big,imposed,due,caused,additional]
      have no := k _ f
      simp [done,Saved,backup,caseOf,release,stopAfter] at no
      omega
  · exact fun h _ a => a.2.2 h

theorem resolved (m : Reading) :
    secure m officer 9 ∧ ¬secure m bystander 9 ∧
    allowed m imposed officer 9 ⟨release,true⟩ ∧
    ¬allowed m imposed officer 9 ⟨release,false⟩ := by
  rw [exact_office _ _ _ (by decide),exact_office _ _ _ (by decide)]
  refine ⟨rfl,by decide,⟨fun _ => rfl,?_,?_⟩,fun a => ?_⟩
  · exact (separation_test _ _ _ _).mpr (.inl rfl)
  · simp [done,Saved,backup,officer,release,stopAfter,caseOf]
  · have h := a.2.2 rfl
    simp [done,Saved,backup,caseOf,release,stopAfter] at h

theorem pressure (m : Reading) (e : Bool) :
    allowed m imposed {officer with effective := e} 9 ⟨release,true⟩ ↔ e = true := by
  cases e
  · constructor
    · intro a
      have h := a.2.2 rfl
      simp [done,Saved,backup,caseOf,release,stopAfter] at h
    · simp
  · exact ⟨fun _ => rfl,fun _ => (resolved _).2.2.1⟩

theorem return_case (m : Reading) (o : Origin) (n : Nat) (b : Bool) (a : Plan) :
    allowed m o bystander n ⟨a,b⟩ ↔ Free m o n b a := by
  simp [allowed,bystander,officer,dutyHere,backup]

end Revision

end Philosophy.Arguments.Violinist
end
