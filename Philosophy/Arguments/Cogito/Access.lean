module

public import Philosophy.Arguments.Cogito.Reasoning

@[expose] public section
namespace Philosophy.Arguments.Cogito

namespace Access
open Cartesian Reasoning
variable {s : Sorts}

/- The selected conception is a doubt by stipulation. The mode records
that the act occurs, without identifying its subject. -/
def doubt (b : Case s) :=
  b.scene.mode b.point.world b.point.time b.point.token = Mode.conceive

def agent (b : Case s) := b.scene.agent b.point.world b.point.time b.point.token

def now (b : Case s) := b.domain b.point.world b.point.time

def sole (b : Case s) (x : s.Candidate) :=
  agent b x ∧ ∀ y, agent b y → y = x

theorem anonymous {b : Case s} (d : doubt b) (g : major b)
    (assigned : ∃ x, agent b x) :
    ∃ x, Thinks b.scene b.point.world b.point.time x ∧ now b x := by
  obtain ⟨x,h⟩ := assigned
  have thinks : Thinks b.scene b.point.world b.point.time x :=
    ⟨b.point.token, Or.inl (Or.inl d),h⟩
  exact ⟨x,thinks,g _ _ _ thinks⟩

theorem centered {b : Case s} (d : doubt b) (mine : agent b b.point.center)
    (g : performsSafely b) : own b ∧ thinking b ∧ present b := by
  have act : own b := ⟨Or.inl d,mine⟩
  exact ⟨act,own_thinks act,token_existence ((performance_iff _ _).mp g) act⟩

/- Test how much an existential bearer premise can transfer for *every*
classification of candidates at the present point. -/
theorem transfer_iff (b : Case s) (assigned : ∃ x, agent b x) :
    (∀ S : s.Candidate → Prop, (∃ x, agent b x ∧ S x) → S b.point.center) ↔
      sole b b.point.center := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := assigned
    exact ⟨h (agent b) ⟨x,hx,hx⟩,fun y hy => (h (· = y) ⟨y,hy,rfl⟩).symm⟩
  · rintro h S ⟨x,hx,sx⟩
    exact h.2 x hx ▸ sx

abbrev Sig : Sorts := ⟨Unit,Unit,Unit,Bool⟩

/- The selected center is always false. Body means union with a body.
The independent existence domain in these witnesses coincides with A. -/
def sample (A : Bool → Prop) (body : Bool) : Case Sig :=
  ⟨⟨fun _ _ _ => .conceive,fun _ _ _ => A,fun _ _ _ => body = true⟩,
    fun _ _ => A,⟨(),(),(),false⟩⟩

theorem grounded (A : Bool → Prop) (body : Bool) : major (sample A body) := by
  rintro _ _ _ ⟨_,_,hx⟩
  exact hx

def other := sample (· = true) false
def joint := sample (fun _ => True) false

/- Third Replies. The determination is made about each subject of
the act. Neither a unique subject nor a rich theory of substance is needed. -/
def subjectRule (b : Case s) (S : s.Candidate → Prop) :=
  ∀ x, agent b x → S x

theorem wrong_center :
    doubt other ∧ major other ∧ sole other true ∧ now other true ∧
    subjectRule other (· = true) ∧ ¬ present other ∧ ¬ own other :=
  ⟨rfl,grounded _ _,⟨rfl,fun _ h => h⟩,rfl,(fun _ h => h),fun h => Bool.noConfusion h,
    fun h => Bool.noConfusion h.2⟩

theorem weak_bearer :
    doubt joint ∧ major joint ∧ own joint ∧ present joint ∧
    ∃ S : Bool → Prop, (∃ x, agent joint x ∧ S x) ∧ ¬ S joint.point.center :=
  ⟨rfl,grounded _ _,⟨Or.inl rfl,True.intro⟩,True.intro,
    (· = true),⟨true,True.intro,rfl⟩,fun h => Bool.noConfusion h⟩

theorem subject {b : Case s} {S : s.Candidate → Prop}
    (d : doubt b) (mine : agent b b.point.center)
    (g : performsSafely b) (rule : subjectRule b S) :
    thinking b ∧ present b ∧ S b.point.center :=
  ⟨(centered d mine g).2.1,(centered d mine g).2.2,rule _ mine⟩

theorem excludes_weak (S : Bool → Prop) (miss : ¬ S joint.point.center) :
    ¬ subjectRule joint S := fun h => miss (h _ True.intro)

/- Extension is attributed to the very subject. Union with a body is
recorded separately. The comparison tests what the act alone settles. -/
structure Reading where
  b : Case Sig
  substance : Bool → Prop
  extended : Bool → Prop

def united (r : Reading) :=
  TrueAt r.b.scene r.b.domain r.b.point (.embodied .self)

def qualifies (r : Reading) :=
  doubt r.b ∧ agent r.b r.b.point.center ∧ major r.b ∧
    subjectRule r.b r.substance

def model (ext union : Bool) : Reading :=
  ⟨sample (· = false) union,(· = false),fun x => x = false ∧ ext = true⟩

theorem comparison (ext union : Bool) :
    let r := model ext union
    Visible r.b = Visible (model false false).b ∧
    qualifies r ∧ sole r.b r.b.point.center ∧
    thinking r.b ∧ present r.b ∧ r.substance r.b.point.center ∧
    (r.extended r.b.point.center ↔ ext = true) ∧ (united r ↔ union = true) := by
  let r := model ext union
  have q : qualifies r := ⟨rfl,rfl,grounded _ _,fun _ h => h⟩
  obtain ⟨th,pr,sub⟩ := subject q.1 q.2.1
    (inference_supports_performance q.2.2.1) q.2.2.2
  exact ⟨rfl,q,⟨rfl,fun _ h => h⟩,th,pr,sub,
    ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩,⟨fun h => h.2,fun h => ⟨pr,h⟩⟩⟩
end Access

end Philosophy.Arguments.Cogito
