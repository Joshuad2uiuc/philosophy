module

public import Philosophy.Arguments.Cogito.Reasoning

@[expose] public section
namespace Philosophy.Arguments.Cogito

namespace Reason
open Cartesian Cartesian.Tests Reasoning

/-- Is the proposed rule true across the stock and exemplified here? -/
def Fits (k : ClassOfActs) :=
  Mine awake.scene k awake.point ∧
  Fixes strongPrior awake (fun b => Grounded b.scene k b.domain)

/-- Can the rule alone warrant existence for every attribution of mode m? -/
def Transfers (k : ClassOfActs) (m : Mode) :=
  ∀ (s : Sorts) (b : Case s), Grounded b.scene k b.domain →
    Mine b.scene (fun x => x = m) b.point → present b

theorem transfer_test (k : ClassOfActs) (m : Mode) :
    Transfers k m ↔ k m := by
  constructor
  · intro h
    let sc : Scene PairSig := ⟨fun _ _ _ => m,fun _ _ _ _ => True,fun _ _ _ => False⟩
    let b : Case PairSig := ⟨sc,fun _ _ _ => k m,⟨(),false,(),()⟩⟩
    exact h PairSig b (fun _ _ _ _ live _ => live) ⟨rfl,True.intro⟩
  · intro hm s b g hit
    exact token_existence g ⟨Eq.mpr (congrArg k hit.1) hm,hit.2⟩

theorem scope_gap :
    Fits Reflective ∧ Fits Mental ∧ Transfers Reflective .avow ∧
    ¬ Transfers Reflective .feel ∧ Transfers Mental .feel ∧ ¬ Transfers Mental .echo := by
  have g : Fixes strongPrior awake (fun b => Grounded b.scene Mental b.domain) :=
    ⟨prior_availability.1.1,fun b h => (inference_iff _ _).mp (prior_availability.1.2 b h)⟩
  refine ⟨⟨awake_act.1, g.1,fun b h => reflective_grounding (g.2 b h)⟩,
    ⟨⟨Or.inl awake_act.1.1,awake_act.1.2⟩,g⟩,
    (transfer_test _ _).mpr (Or.inr rfl),?_,
    (transfer_test _ _).mpr (Or.inr rfl),?_⟩
  · intro h
    rcases (transfer_test _ _).mp h with h | h <;> cases h
  · intro h
    rcases (transfer_test _ _).mp h with (h | h) | h <;> cases h

/-- This instance is a conception. The recorder and the later silence
place upper bounds on any rule that fits this particular stock. -/
theorem bounds (k : ClassOfActs) :
    Fits k ↔ k .conceive ∧ ∀ m, k m → Mental m := by
  constructor
  · intro fit
    have g : Grounded scene k domain := fit.2.2 awake fit.2.1
    refine ⟨fit.1.1,?_⟩
    intro m live
    cases m with
    | conceive => exact Or.inl (Or.inl rfl)
    | avow => exact Or.inl (Or.inr rfl)
    | feel => exact Or.inr rfl
    | echo =>
      exact (replay_absent (g .recorder .now .affirmation .ada live rfl)).elim
    | idle =>
      have h := g .waking .later .affirmation .ada live rfl
      cases h.1
  · rintro ⟨here,sub⟩
    refine ⟨⟨here,rfl⟩,prior_availability.1.1,?_⟩
    intro b hb w t e x live who
    exact prior_availability.1.2 b hb w t x ⟨e,sub _ live,who⟩

theorem full_scope (k : ClassOfActs) (fit : Fits k) :
    (Transfers k .avow ∧ Transfers k .feel) ↔ (∀ m, k m ↔ Mental m) := by
  obtain ⟨here,sub⟩ := (bounds k).mp fit
  constructor
  · rintro ⟨speak,sense⟩ m
    refine ⟨sub m,?_⟩
    rintro ((rfl | rfl) | rfl)
    · exact here
    · exact (transfer_test _ _).mp speak
    · exact (transfer_test _ _).mp sense
  · intro h
    exact ⟨(transfer_test _ _).mpr ((h _).mpr (Or.inl (Or.inr rfl))),
      (transfer_test _ _).mpr ((h _).mpr (Or.inr rfl))⟩

/-- No initial entry. The only possible new entry is the rule under
consideration. An unimpeded occasion suffices for entry. -/
def Uptake (k : ClassOfActs) (occasion interference entered : Prop) :=
  Fits k ∧ ((occasion ∧ ¬ interference) → entered)

def CanApply (k : ClassOfActs) (entered : Prop) (m : Mode) :=
  entered ∧ Transfers k m

theorem recognition :
    Allowed strongPrior openPrior awake false .attend ∧
    ¬ Allowed strongPrior openPrior awake false .applyMajor ∧
    Fixes (learn strongPrior own) awake present ∧
    (∀ e, Uptake Mental True False e → CanApply Mental e .feel) ∧
    (∀ e, Uptake Mental True True e) ∧
    Uptake Mental False False False ∧ ¬ CanApply Mental False .feel := by
  obtain ⟨directOK,cite,_,_,now⟩ := ledger_test false
  have fit := scope_gap.2.1
  exact ⟨directOK,fun h => Bool.noConfusion (cite.mp h),now,
    fun _ u => ⟨u.2 ⟨True.intro,id⟩,scope_gap.2.2.2.2.1⟩,
    fun _ => ⟨fit,fun h => (h.2 True.intro).elim⟩,⟨fit,fun h => h.1⟩,fun h => h.1⟩

end Reason

end Philosophy.Arguments.Cogito
