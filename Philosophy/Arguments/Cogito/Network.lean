module

public import Philosophy.Arguments.Cogito.Language
public import Philosophy.Arguments.Cogito.Access
public import Philosophy.Arguments.Cogito.Reason
public import Philosophy.Arguments.Cogito.Time
public import Philosophy.Arguments.Cogito.Certainty

@[expose] public section
namespace Philosophy.Arguments.Cogito

namespace Network
open Inquiry Reasoning Cartesian
/- First test. The unrestricted candidate for "I" need not be a thinker.
   A global law can be true even if the meditator never cites it. -/
abbrev Episode := Case Access.Sig
def aDoubt : Claim Episode := fun b => Access.doubt b ∧ major b
def mine : Claim Episode := fun b => Access.agent b b.point.center
def here : Claim Episode := present

theorem shift : aDoubt challenges here :=
  ⟨Access.other,⟨Access.wrong_center.1,Access.wrong_center.2.1⟩,
   Access.wrong_center.2.2.2.2.2.1⟩

theorem cogito : aDoubt alongside mine supports here := by
  refine ⟨⟨Access.joint,⟨rfl,Access.weak_bearer.2.1⟩,True.intro⟩,?_⟩
  rintro b ⟨⟨d,law⟩,who⟩
  exact (Access.centered d who (inference_supports_performance law)).2.2

/- An interface across modules. The first date is an owned conception.
   At the second date test a bare feeling, not a new reflection.
   There is a single subject. Thinking and existence are separately interpreted.
   Validity of the *candidate* rule is varied, never assumed to equal major. -/
structure History where
  event : Case PairSig
  cause : Time.Support

def context (k : ClassOfActs) : Claim History := fun h =>
  let b := h.event
  b.point.time = false ∧ Access.doubt b ∧ Access.agent b b.point.center ∧
  Grounded b.scene k b.domain ∧ mindAlwaysThinks b ∧
  Time.Needs b h.cause ∧ Time.Test h.cause ∧ Time.Effective b h.cause ∧
  Time.Positive h.cause
def sensation : Claim History := fun h =>
  h.event.scene.mode () true () = .feel ∧ h.event.scene.agent () true () ()
def sustained : Claim History := fun h => h.cause.otherAct true
def survives : Claim History := fun h => existsAt true h.event
def first : Claim History := fun h => existsAt false h.event
def initialSupport : Claim History := fun h => h.cause.otherAct false
def sameEvidence : Relation History := fun h g => Visible h.event = Visible g.event

/-- In stress cases a sensation is attributed at the second date but no
existence is stipulated there. These cases test proposed links. -/
def sample (later : Mode) (alive : Bool) : History :=
  ⟨⟨⟨fun _ t _ => if t then later else .conceive,fun _ _ _ _ => True,
      fun _ _ _ => False⟩,fun _ t _ => t = false ∨ alive = true,
    ⟨(),false,(),()⟩⟩, Time.outside alive⟩

theorem sample_ok (k : ClassOfActs) (m : Mode) (alive : Bool)
    (g : k m → alive = true) (w : alive = true → Mental m) :
    context k (sample m alive) := by
  refine ⟨rfl,rfl,True.intro,?_,?_,fun _ h => Or.inr h,⟨id,id,id⟩,fun _ h => h,id⟩
  · rintro _ (_|_) _ _ live _
    · exact Or.inl rfl
    · exact Or.inr (g live)
  · rintro (_|_) h
    · exact ⟨(),Or.inl (Or.inl rfl),True.intro⟩
    · exact ⟨(),w (h.elim (fun bad => by cases bad) id),True.intro⟩

theorem living (k : ClassOfActs) : context k (sample .feel true) :=
  sample_ok k .feel true (fun _ => rfl) (fun _ => Or.inr rfl)

theorem local_step (k : ClassOfActs) (fit : Reason.Fits k) :
    context k supports first := by
  refine ⟨⟨_,living k⟩,?_⟩
  rintro h ⟨date,d,who,law,_⟩
  have live : Live h.event.scene k h.event.point :=
    Eq.mpr (congrArg k d) ((Reason.bounds k).mp fit).1
  rw [show first h = existsAt false h.event from rfl,← date]
  exact token_existence law (p:=h.event.point) ⟨live,who⟩

theorem current_dependence (k : ClassOfActs) (fit : Reason.Fits k) :
    context k supports initialSupport := by
  refine ⟨(local_step k fit).1,fun h ok => ?_⟩
  have ex := (local_step k fit).2 h ok
  obtain ⟨_,_,_,_,_,need,test,_,strong⟩ := ok
  exact Time.present_other ex need strong test.2.1 test.2.2

theorem later_link (k : ClassOfActs) :
    context k alongside survives supports sustained := by
  refine ⟨⟨sample .feel true,living k,Or.inr rfl⟩,?_⟩
  rintro h ⟨⟨_,_,_,_,_,need,test,_⟩,ex⟩
  exact Time.dependence need test ex

/-- A downstream inference detects a missing case in an upstream definition. -/
theorem conservation_test (k : ClassOfActs) :
    (context k alongside sensation supports sustained) ↔ k .feel := by
  constructor
  · intro link
    by_cases yes : k .feel
    · exact yes
    have bad := sample_ok k .feel false (fun h => (yes h).elim) (fun h => by cases h)
    have z := link.2 (sample .feel false) ⟨bad,rfl,True.intro⟩
    exact z.elim (fun h => by cases h) (fun h => by cases h)
  · intro includeFeel
    refine ⟨⟨sample .feel true,living k,rfl,True.intro⟩,?_⟩
    rintro h ⟨ctx,sense⟩
    have law := ctx.2.2.2.1
    have ex : survives h := law () true () () (Eq.mpr (congrArg k sense.1) includeFeel) sense.2
    exact (later_link k).2 h ⟨ctx,ex⟩

theorem joint_scope (k : ClassOfActs) (fit : Reason.Fits k) :
    (Reason.Transfers k .avow ∧ (context k alongside sensation supports sustained))
    ↔ (∀ m, k m ↔ Mental m) := by
  rw [conservation_test, ← Reason.transfer_test k .feel]
  exact Reason.full_scope k fit

theorem regressions :
    (context Reflective supports initialSupport) ∧
    ¬ (context Reflective alongside sensation supports sustained) ∧
    (context Mental alongside sensation supports sustained) ∧
    ¬ Reason.Transfers Mental .echo := by
  refine ⟨current_dependence _ Reason.scope_gap.1,fun link => ?_,
    (conservation_test _).mpr (Or.inr rfl),Reason.scope_gap.2.2.2.2.2⟩
  rcases (conservation_test _).mp link with h | h <;> cases h

theorem alternatives (k : ClassOfActs) (fit : Reason.Fits k) :
    (somewhere[sameEvidence] (context k alongside survives)) (sample .feel true) ∧
    (somewhere[sameEvidence] (context k alongside denies survives)) (sample .feel true) := by
  have no : ¬ k .idle := fun h => Tests.not_idle (((Reason.bounds k).mp fit).2 .idle h)
  exact ⟨⟨sample .feel true,rfl,living k,Or.inr rfl⟩,
    ⟨sample .idle false,rfl,sample_ok k .idle false (fun h => (no h).elim)
      (fun h => by cases h), fun h => h.elim (fun v => by cases v) (fun v => by cases v)⟩⟩

/- An independent historical challenge. Earlier pain can occur without
   attention to a proposition about the self. Attention and remembering
   are separate observations, not extra modes smuggled into Mental. -/
structure Child where
  b : Case PairSig
  aware : Prop
  attendsRule : Prop
  statesRule : Prop
  remembersPain : Prop
  traceRemains : Prop
  judgesSelf : Prop

def pain : Claim Child := fun x =>
  x.b.scene.mode () false () = .feel ∧ x.b.scene.agent () false () ()
def immediate : Claim Child := fun x => x.aware
def attention : Claim Child := fun x => x.attendsRule
def articulated : Claim Child := fun x => x.statesRule
def memory : Claim Child := fun x => x.remembersPain
def early : Claim Child := fun x => existsAt false x.b
def later : Claim Child := fun x => existsAt true x.b
def lawOfMind : Claim Child := fun x => major x.b ∧ mindAlwaysThinks x.b
def uptake : Claim Child := fun x =>
  Reason.Uptake Mental x.attendsRule False x.statesRule
def absorbed : Claim Child := pain alongside immediate alongside
  denies attention alongside denies articulated alongside lawOfMind alongside uptake

def infant (lives : Bool) : Child :=
  ⟨⟨⟨fun _ t _ => if t then (if lives then .conceive else .idle) else .feel,
     fun _ _ _ _ => True,fun _ _ _ => False⟩,
    fun _ t _ => t = false ∨ lives = true,⟨(),false,(),()⟩⟩,
    True,False,False,False,lives = true,False⟩

theorem both_infants (lives : Bool) : absorbed (infant lives) := by
  refine ⟨⟨rfl,True.intro⟩,True.intro,id,id,⟨?_,?_⟩,Reason.recognition.2.2.2.2.2.1⟩
  · rintro _ (_|_) _ ⟨_,live,_⟩
    · exact Or.inl rfl
    · cases lives
      · exact (Tests.not_idle live).elim
      · exact Or.inr rfl
  · rintro (_|_) h
    · exact ⟨(),Or.inr rfl,True.intro⟩
    · cases lives
      · exact h.elim (fun e => by cases e) (fun e => by cases e)
      · exact ⟨(),Or.inl (Or.inl rfl),True.intro⟩

theorem awareness_rule : pain alongside lawOfMind supports early := by
  have ok := both_infants false
  refine ⟨⟨_,ok.1,ok.2.2.2.2.1⟩,?_⟩
  rintro x ⟨⟨m,who⟩,g,_⟩
  exact g () false () ⟨(),Or.inr m,who⟩

def collapse : Claim Child := fun x => immediate x → articulated x

theorem infant_objection : absorbed attacks collapse := by
  refine ⟨⟨⟨_,both_infants true⟩,fun _ h bad => h.2.2.2.1 (bad h.2.1)⟩,
    ⟨{infant true with statesRule := True},fun _ => True.intro⟩⟩

theorem forgotten : (absorbed alongside later alongside (fun x => x.traceRemains)) challenges memory :=
  ⟨infant true,⟨both_infants true,Or.inr rfl,rfl⟩,id⟩

theorem no_forecast : (absorbed challenges later) ∧ (absorbed challenges denies later) ∧
    Visible (infant true).b = Visible (infant false).b :=
  ⟨⟨infant false,both_infants false,fun h => h.elim (fun e => by cases e) (fun e => by cases e)⟩,
   ⟨infant true,both_infants true,fun h => h (Or.inr rfl)⟩,rfl⟩

/- Cross-reading of "attention". The first two sufficient grounds here are
   abstract, never the cogito substituted as a proof of divine reliability.
   A present experience has to be separated from attention to a named ground. -/
structure Review where
  history : History
  attendingGround : Prop
  retainsResult : Prop

def reflectingNow : Claim Review := fun v => context Mental v.history
def attendsProof : Claim Review := fun v => v.attendingGround
def proofAt (v : Review) := Certainty.trial True v.attendingGround False False
def assurance : Claim Review := fun v => Certainty.Use (proofAt v) none
def retained : Claim Review := fun v => v.retainsResult
def usableLater : Claim Review := fun v =>
  Certainty.Use (Certainty.later (proofAt v) v.retainsResult) (some .triangle)
def reviewCase (seen kept : Prop) : Review := ⟨sample .feel true,seen,kept⟩

theorem cannot_borrow : reflectingNow challenges assurance :=
  ⟨reviewCase False False, living Mental,fun proof =>
    ((Certainty.routes True False False False).mp proof).2.elim id id⟩

/-- Remove the idle cogito premise. Only access to the second ground
and retention of the earned conclusion vary in this route. -/
theorem reduce_review (v : Review) :
    usableLater v ↔ attendsProof v ∧ retained v := by
  unfold usableLater proofAt
  rw [(Certainty.retention True v.attendingGround False v.retainsResult).1]
  simp [attendsProof,retained]

theorem cross_check :
    (attendsProof alongside retained supports usableLater) ∧
    (reflectingNow alongside retained challenges usableLater) ∧
    (reflectingNow alongside attendsProof challenges usableLater) := by
  refine ⟨⟨⟨reviewCase True True,True.intro,True.intro⟩,?_⟩,
    ⟨reviewCase False True,⟨living Mental,True.intro⟩,?_⟩,
    ⟨reviewCase True False,⟨living Mental,True.intro⟩,?_⟩⟩
  · exact fun v h => (reduce_review v).mpr h
  · exact fun u => ((reduce_review _).mp u).1
  · exact fun u => ((reduce_review _).mp u).2

/-- The singular judgment and explicit entry of the general rule
are distinct. Even with no rule entered, this study leaves the
first-person judgment open. -/
def selfJudgment : Claim Child := fun x => x.judgesSelf

theorem singular_open :
    (absorbed challenges selfJudgment) ∧ (absorbed challenges denies selfJudgment) ∧
    (∃ x y, absorbed x ∧ absorbed y ∧ x.b = y.b ∧
      x.aware = y.aware ∧ x.statesRule = y.statesRule ∧
      ¬ selfJudgment x ∧ selfJudgment y) := by
  let a := infant true
  let b := { a with judgesSelf := True }
  have ha : absorbed a := both_infants true
  have hb : absorbed b := ha
  exact ⟨⟨a,ha,id⟩,⟨b,hb,fun h => h True.intro⟩,
    ⟨a,b,ha,hb,rfl,rfl,rfl,id,True.intro⟩⟩

/-- Translation between the case-based information update and the argument
library. Keep the actual-case requirement when moving in either direction. -/
theorem information_bridge {s : Sorts} (i evidence q : Info s) (a : Case s) :
    Fixes (learn i evidence) a q ↔
    (i a ∧ evidence a) ∧ ((i alongside evidence) supports q) := by
  constructor
  · intro h
    exact ⟨h.1, ⟨a, h.1⟩, h.2⟩
  · rintro ⟨ha, _, step⟩
    exact ⟨ha, step⟩

/-- Attention and retention may vary freely in this extension. -/
theorem review_covers (h : History) : ∃ v : Review, v.history = h :=
  ⟨⟨h, False, False⟩,rfl⟩

theorem review_import (k : ClassOfActs) (fit : Reason.Fits k) :
    (readAs Review.history (context k) supports readAs Review.history first) ∧
    (readAs Review.history (context k) challenges readAs Review.history survives) := by
  refine ⟨(translate Review.history review_covers _ _).mpr (local_step k fit),
          (translate_challenge Review.history review_covers _ _).mpr ?_⟩
  obtain ⟨h,_,ctx,ceased⟩ := (alternatives k fit).2
  exact ⟨h,ctx,ceased⟩
end Network

end Philosophy.Arguments.Cogito
