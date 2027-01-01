module

public import Philosophy.Epistemology.SleepingBeauty.Pust

/-!
# Which Monday question can Beauty use?

Pust (2012), §§I, VI–VII, challenges an inference shared by Elga (2000)
and Lewis (2001). Their numbers can agree with an earlier conditional
even when the later thought is missing from the earlier domain.

We reuse the original weights and premises. The proxy test is a rival
reading. It compares answers across the two possible days. To test the
role of an unchanged date we also allow the later question to have a
different answer on one or both of the earlier alternatives.
-/

@[expose] public section
namespace Philosophy.Critiques.Beauty
open Philosophy.Epistemology.SleepingBeauty
open Pust

variable {w : Table} {after days sunday : Odds} {e : Lewis.Evidence}
  {early late : Nat}

/-- Keep the conditional and vary only the moment of the object.
The earlier question is usable. The later one is absent. -/
private theorem separate (elapsed : early < late) (update : w.Update after) :
    ByRestriction w early (.nowMonday early) after ∧
    ¬ ByRestriction w early (.nowMonday late) after := by
  exact ⟨⟨w.onMonday, by simp [row], update⟩, (indexical_barrier elapsed).2⟩

/-- The backward calculation E1–E5 survives as arithmetic. It does not
show that the later item was available for conditioning at waking. -/
theorem elga_identity (elapsed : early < late) (protocol : w.Protocol)
    (learn : days.Same w.daysGivenTails) (equal : days.Has 1 2)
    (update : w.Update after) (fair : after.Has 1 2) :
    w.awake.Has 1 3 ∧ w.onMonday.Has 1 2 ∧
    ByRestriction w early (.nowMonday early) after ∧
    ¬ ByRestriction w early (.nowMonday late) after :=
  ⟨Elga.one_third protocol (Elga.tails_indifference learn equal) update fair,
    (Odds.same_iff update 1 2).mp fair, separate elapsed update⟩

/-- L5 is still a conditional that Beauty can calculate at waking.
The step to L6 needs a reason for using it as her later credence. -/
theorem lewis_identity (elapsed : early < late) (fair : sunday.Has 1 2)
    (noNews : ¬e.uncentered) (inertia : Lewis.Inertia e sunday w)
    (protocol : w.Protocol) (symmetry : w.Symmetry) (update : w.Update after) :
    w.awake.Has 1 2 ∧ w.onMonday.Has 2 3 ∧ after.Has 2 3 ∧
    ByRestriction w early (.nowMonday early) after ∧
    ¬ ByRestriction w early (.nowMonday late) after := by
  obtain ⟨first,second⟩ :=
    Lewis.half_then_two_thirds fair noNews inertia protocol symmetry update
  exact ⟨first, (Odds.same_iff update 2 3).mp second, second, separate elapsed update⟩

/-- Each day is an alternative at waking. The parameter records whether
it will be Monday when the announcement is made in that alternative.
A proxy must agree throughout and supply the answer by restriction. -/
def Substitute (v : Table) (time : Nat) (laterMonday : Day → Prop) (answer : Odds) : Prop :=
  ∃ t, todayMonday t = laterMonday ∧ ByRestriction v time (.nowMonday t) answer

/-- Exact cost of the rival rule. Even a correct numerical answer cannot
supply a proxy when the Monday question changes its extension. -/
theorem substitute_iff (time : Nat) (laterMonday : Day → Prop) :
    Substitute w time laterMonday after ↔
      todayMonday time = laterMonday ∧ w.Update after := by
  constructor
  · rintro ⟨t,same,works⟩
    have proxy : ByProxy w time time after := ⟨t,rfl,works⟩
    exact ⟨same,(proxy_iff _ _).mp proxy⟩
  · rintro ⟨rfl,update⟩
    exact (proxy_iff time time).mpr update

/-- Two possibly differently scaled tables with the same specified
fraction give the same probability. The denominator is positive. -/
private theorem same_value {a b : Odds} {n d : Nat} (ha : a.Has n d) (hb : b.Has n d) :
    a.Same b := by
  refine ⟨ha.1,hb.1,Nat.eq_of_mul_eq_mul_right ha.2.1 ?_⟩
  rw [Nat.mul_right_comm a.yes, Nat.mul_right_comm b.yes, ha.2.2, hb.2.2,
    Nat.mul_right_comm n]

/-- Grant the later half and the tails reasoning. In this family the
backward inference has a converse. A waking third and an unchanged
Monday question suffice for the proposed substitution. -/
theorem elga_proxy (time : Nat) (laterMonday : Day → Prop) (protocol : w.Protocol)
    (learn : days.Same w.daysGivenTails) (equal : days.Has 1 2) (fair : after.Has 1 2) :
    Substitute w time laterMonday after ↔
      todayMonday time = laterMonday ∧ w.awake.Has 1 3 := by
  have symmetry := Elga.tails_indifference learn equal
  rw [substitute_iff]
  refine and_congr_right fun _ => ⟨fun u => Elga.one_third protocol symmetry u fair, ?_⟩
  intro third
  have self : w.Update w.onMonday := Odds.same_refl protocol.2.1
  apply same_value fair
  apply (Elga.monday_balance self).mpr
  have absent := protocol.1
  unfold Table.Symmetry at symmetry
  simp only [Odds.Has, Odds.total, Table.awake] at third
  omega

/-- Grant the Sunday argument and equal tails weights. The forward
inference has the matching converse. The waking half stands independently. -/
theorem lewis_proxy (time : Nat) (laterMonday : Day → Prop) (fair : sunday.Has 1 2)
    (noNews : ¬e.uncentered) (inertia : Lewis.Inertia e sunday w)
    (protocol : w.Protocol) (symmetry : w.Symmetry) :
    w.awake.Has 1 2 ∧ (Substitute w time laterMonday after ↔
      todayMonday time = laterMonday ∧ after.Has 2 3) := by
  have first := Lewis.retains fair noNews inertia
  have self : w.Update w.onMonday := Odds.same_refl protocol.2.1
  have conditional := Lewis.two_thirds protocol symmetry self first
  rw [substitute_iff]
  exact ⟨first,and_congr_right fun _ =>
    ⟨fun u => Lewis.two_thirds protocol symmetry u first, fun h => same_value h conditional⟩⟩

/-- Keep a later half on any scale. Two live priors agree on the
hypothetical tails interview. Only the one using the substitution yields
Elga's third. Removing the substitution leaves his answer possible. -/
theorem elga_fair (early late : Nat) (fair : after.Has 1 2) :
    ∃ (a b : Table) (tails : Odds),
      a.Protocol ∧ b.Protocol ∧ tails.Has 1 2 ∧
      tails.Same a.daysGivenTails ∧ tails.Same b.daysGivenTails ∧
      (a.Update after ∧ ByProxy a early late after ∧ a.awake.Has 1 3) ∧
      (¬b.Update after ∧ ¬ByProxy b early late after ∧ b.awake.Has 1 2 ∧
        ¬b.awake.Has 1 3) := by
  obtain ⟨a,x,tails,pa,learn,equal,ua,hx,_⟩ := Elga.possible
  obtain ⟨b,s,_,e,hs,news,inertia,pb,sym,_,_⟩ := Lewis.possible
  have u : a.Update after := same_value fair ((Odds.same_iff ua 1 2).mp hx)
  have half := Lewis.retains hs news inertia
  have no := two_halves_require_revision pb half fair
  have split : b.daysGivenTails.Has 1 2 := by
    have live := pb.2.2
    have absent := pb.1
    unfold Table.Symmetry at sym
    simp only [Odds.Has, Odds.total, Table.daysGivenTails, Table.onTuesday] at live ⊢
    omega
  refine ⟨a,b,tails,pa,pb,equal,learn,same_value equal split,
    ⟨u,(proxy_iff _ _).mpr u,Elga.one_third pa (Elga.tails_indifference learn equal) u fair⟩,
    no, fun h => no ((proxy_iff _ _).mp h), half, ?_⟩
  unfold Odds.Has at half ⊢
  omega

/-- The earlier conditional stays at two thirds. Even with the date
fixed, keeping the later half costs the equation and the proxy. Using
the earlier conditional as a different answer restores both. -/
theorem lewis_fair (early late : Nat) (fair : sunday.Has 1 2)
    (noNews : ¬e.uncentered) (inertia : Lewis.Inertia e sunday w)
    (protocol : w.Protocol) (symmetry : w.Symmetry) (later : after.Has 1 2) :
    w.awake.Has 1 2 ∧ w.onMonday.Has 2 3 ∧
    ¬ w.Update after ∧ ¬ ByProxy w early late after ∧
    ∃ answer : Odds, answer.Has 2 3 ∧ w.Update answer ∧ ByProxy w early late answer := by
  obtain ⟨half,conditional,_⟩ := keep_prior fair noNews inertia protocol symmetry
  have no := two_halves_require_revision protocol half later
  have self : w.Update w.onMonday := Odds.same_refl protocol.2.1
  exact ⟨half,conditional,no,fun h => no ((proxy_iff _ _).mp h),
    w.onMonday,conditional,self,(proxy_iff _ _).mpr self⟩

end Philosophy.Critiques.Beauty
end
