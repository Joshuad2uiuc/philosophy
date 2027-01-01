module

public import Philosophy.Arguments.Cogito.Reasoning

@[expose] public section
namespace Philosophy.Arguments.Cogito

namespace Time
open Reasoning

/- false denotes now and true the later sample. Each causal predicate is
   indexed by the date of the effect on the designated subject. -/
structure Support where
  selfAct : Bool → Prop
  otherAct : Bool → Prop
  otherAble : Bool → Prop
  forwardPower : Prop
  noticed : Prop

def Needs (b : Case PairSig) (c : Support) : Prop :=
  ∀ t, existsAt t b → c.selfAct t ∨ c.otherAct t

def Effective (b : Case PairSig) (c : Support) : Prop :=
  ∀ t, c.otherAct t → existsAt t b

def Test (c : Support) : Prop :=
  (c.selfAct true → c.forwardPower) ∧
  (c.forwardPower → c.noticed) ∧ ¬ c.noticed

variable {b : Case PairSig} {c : Support}

theorem dependence (need : Needs b c) (test : Test c) :
    existsAt true b → c.otherAct true := by
  intro later
  exact (need true later).elim (fun me => (test.2.2 (test.2.1 (test.1 me))).elim) id

theorem later_thought (need : Needs b c) (test : Test c)
    (effect : Effective b c) (law : major b) (mind : mindAlwaysThinks b) :
    Cartesian.Thinks b.scene b.point.world true b.point.center ↔ c.otherAct true :=
  (thought_at_iff law mind true).trans ⟨dependence need test,effect true⟩

def outside (f : Bool) : Support :=
  ⟨fun _ => False, fun t => t = false ∨ f = true, fun _ => True, False, False⟩

theorem branches :
    Visible (continuation true) = Visible (continuation false) ∧
    ∀ f, let a := continuation f
         let d := outside f
         major a ∧ mindAlwaysThinks a ∧ own a ∧ present a ∧
         Test d ∧ Needs a d ∧ Effective a d ∧ d.otherAct false ∧
         (∀ t, d.otherAble t) ∧ (existsAt true a ↔ f = true) := by
  refine ⟨survival_still_open.1,?_⟩
  intro f
  obtain ⟨law,mind,mine,now,later,_⟩ := survival_still_open.2 f
  exact ⟨law,mind,mine,now,⟨id,id,id⟩,
    fun t h => Or.inr (by cases t with
      | false => exact Or.inl rfl
      | true => exact Or.inr (later.mp h)),
    fun t h => by
      cases t with
      | false => exact now
      | true => exact later.mpr (h.elim (fun e => by cases e) id),
    Or.inl rfl,fun _ => True.intro,later⟩

/- A cause at this instant might have only punctual power. In the
   stronger reading current self-support implies power to continue. -/
def Positive (c : Support) := c.selfAct false → c.forwardPower

theorem present_other (now : existsAt false b) (need : Needs b c)
    (strong : Positive c) (aware : c.forwardPower → c.noticed)
    (none : ¬ c.noticed) : c.otherAct false :=
  (need false now).elim (fun me => (none (aware (strong me))).elim) id

theorem revised_branches (f : Bool) :
    Positive (outside f) ∧
    ((outside f).otherAct true ↔ f = true) ∧
    (existsAt true (continuation f) ↔ f = true) :=
  ⟨id,⟨fun h => h.elim (fun e => by cases e) id,Or.inr⟩,
   (survival_still_open.2 f).2.2.2.2.1⟩

/- Current self-support only, with no power to continue. -/
theorem punctual :
    ∃ d, Needs (continuation false) d ∧ Test d ∧ Effective (continuation false) d ∧
      ¬ Positive d ∧ ¬ d.otherAct false := by
  refine ⟨⟨fun t => t = false, fun _ => False, fun _ => False, False, False⟩,
    ?_,⟨fun h => (by cases h),id,id⟩,fun _ h => h.elim,fun h => h rfl,id⟩
  intro t h
  cases t with
  | false => exact Or.inl rfl
  | true => exact (Bool.noConfusion (((survival_still_open.2 false).2.2.2.2.1).mp h))

/- Current external support followed by newly acquired self-support. -/
theorem acquired :
    ∃ d, Needs (continuation true) d ∧ Effective (continuation true) d ∧
      Positive d ∧ (d.forwardPower → d.noticed) ∧ ¬ d.noticed ∧
      d.otherAct false ∧ d.selfAct true ∧ ¬ d.forwardPower ∧ ¬ d.otherAct true :=
  ⟨⟨fun t => t = true,fun t => t = false,fun _ => True,False,False⟩,
   fun t _ => by cases t with
     | false => exact Or.inr rfl
     | true => exact Or.inl rfl,
   fun _ h => (by cases h; exact (future_contrast.2 true).2.2.1),
   fun h => (by cases h),id,id,rfl,rfl,id,fun h => by cases h⟩

theorem missing_cause :
    ∃ d, Test d ∧ Positive d ∧ Effective (continuation true) d ∧
      ¬ Needs (continuation true) d ∧ ¬ d.otherAct false ∧ ¬ d.otherAct true :=
  ⟨⟨fun _ => False, fun _ => False, fun _ => False, False, False⟩,
   ⟨id,id,id⟩,id,fun _ h => h.elim,
   fun h => (h false (future_contrast.2 true).2.2.1).elim id id,id,id⟩

theorem unnoticed :
    ∃ d, Needs (continuation true) d ∧ Positive d ∧
      (d.selfAct true → d.forwardPower) ∧ d.forwardPower ∧ ¬ d.noticed ∧
      ¬ d.otherAct false ∧ ¬ d.otherAct true :=
  ⟨⟨fun _ => True, fun _ => False, fun _ => False, True, False⟩,
   fun _ _ => Or.inl True.intro,id,id,True.intro,id,id,id⟩

end Time

end Philosophy.Arguments.Cogito
