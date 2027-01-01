module

public import Philosophy.Epistemology.SleepingBeauty.Lewis

/-!
# Joel Pust, Conditionalization and Essentially Indexical Credence

The Journal of Philosophy 109 (2012), §§I, VI–VII. The numerical
inconsistency in (1)–(5) is credited to Dorr in note 8. The domain
objection is a separate interpretive step. The results below grant a
time-specific object of credence for that reading. They leave open
rival accounts that identify the two objects across times.
-/

@[expose] public section
namespace Philosophy.Epistemology.SleepingBeauty.Pust
open Lewis

variable {w : Table} {after : Odds}

/-- Under (4) and (5) the update would raise any positive waking
credence in heads. This requires neither indifference nor a fair toss. -/
theorem strict_gain (protocol : w.Protocol) (positive : 0 < w.awake.yes)
    (update : w.Update after) :
    w.awake.yes * after.total < after.yes * w.awake.total := by
  apply (rise_iff update).mpr
  obtain ⟨absent,_,live⟩ := protocol
  simp only [Table.awake, Table.onTuesday, Odds.total, absent, Nat.zero_add,
    Nat.add_zero] at positive live
  rw [absent,Nat.zero_mul]
  exact Nat.mul_pos positive live

/-- Keep (1), (2), (4) and (5). The numerical equation (3) must go. -/
theorem two_halves_require_revision (protocol : w.Protocol)
    (first : w.awake.Has 1 2) (second : after.Has 1 2) :
    ¬w.Update after := by
  intro update
  have positive : 0 < w.awake.yes := by unfold Odds.Has at first; omega
  have rise := strict_gain protocol positive update
  have h : w.awake.total = 2 * w.awake.yes := by unfold Odds.Has at first; omega
  have k : after.total = 2 * after.yes := by unfold Odds.Has at second; omega
  rw [h,k] at rise
  exact (Nat.ne_of_lt rise) (by ac_rfl)

/-- Starting with any Lewis instance, keep the fair coin verdict after
the announcement as well. Its conditional on the earlier Monday event is
still two thirds. There is no obligation here to take that conditional. -/
theorem keep_prior {sunday : Odds} {e : Evidence}
    (fair : sunday.Has 1 2) (noNews : ¬e.uncentered) (inertia : Inertia e sunday w)
    (protocol : w.Protocol) (symmetry : w.Symmetry) :
    w.awake.Has 1 2 ∧ w.onMonday.Has 2 3 ∧
      ∃ later : Odds, later.Has 1 2 ∧ ¬w.Update later := by
  have update : w.Update w.onMonday := Odds.same_refl protocol.2.1
  obtain ⟨first,conditional⟩ := half_then_two_thirds fair noNews inertia protocol symmetry update
  exact ⟨first,conditional,sunday,fair,two_halves_require_revision protocol first fair⟩

/-- A single comparison on live models. Lewis and the double-halfer can
use literally the same prior. The existential result gives no general
defense of double-halfing (Pust, note 45). -/
theorem three_policies :
    ∃ (a b : Table) (x y z : Odds),
      a.Protocol ∧ b.Protocol ∧ a.Symmetry ∧ b.Symmetry ∧
      (a.Update x ∧ a.awake.Has 1 3 ∧ x.Has 1 2 ∧ GainsSixth a.awake x) ∧
      (b.Update y ∧ b.awake.Has 1 2 ∧ y.Has 2 3 ∧ GainsSixth b.awake y) ∧
      (¬b.Update z ∧ z.Has 1 2 ∧ b.onMonday.Has 2 3) := by
  obtain ⟨a,x,days,pa,tails,indiff,ua,future,_⟩ := Elga.possible
  obtain ⟨b,s,y,e,fair,news,inertia,pb,sb,ub,_⟩ := Lewis.possible
  have sa := Elga.tails_indifference tails indiff
  obtain ⟨early,half,late,ge,gl⟩ :=
    shared_gain pa sa ua future pb sb ub fair news inertia
  obtain ⟨_,conditional,z,second,revision⟩ := keep_prior fair news inertia pb sb
  exact ⟨a,b,x,y,z,pa,pb,sa,sb,⟨ua,early,future,ge⟩,⟨ub,half,late,gl⟩,
    revision,second,conditional⟩

/-- Relax (4) while retaining (5). Both halves and the update coexist
when the protocol permits a heads-Tuesday awakening. -/
theorem heads_on_tuesday :
    ∃ (v : Table) (later : Odds), v.OpenDays ∧ 0 < v.ht ∧
      v.Symmetry ∧ v.awake.Has 1 2 ∧ later.Has 1 2 ∧ v.Update later := by
  refine ⟨⟨1,1,1,1⟩,⟨1,1⟩,?_⟩
  simp [Table.OpenDays,Table.Symmetry,Table.awake,Table.onMonday,Table.onTuesday,
    Table.Update,Odds.Same,Odds.Has,Odds.total]

/-- If Tuesday is null, excluding heads there does not give a defined
conditional probability of zero. The numerical update can preserve half. -/
theorem null_tuesday :
    ∃ (v : Table) (later : Odds), v.ht = 0 ∧ ¬v.OpenDays ∧
      ¬v.onTuesday.Has 0 1 ∧ v.awake.Has 1 2 ∧ later.Has 1 2 ∧ v.Update later := by
  refine ⟨⟨1,1,0,0⟩,⟨1,1⟩,?_⟩
  simp [Table.OpenDays,Table.awake,Table.onMonday,Table.onTuesday,
    Table.Update,Odds.Same,Odds.Has,Odds.total]

/-- Two readings of the object learned. A temporal item includes the
moment of attribution. A purely personal item has no such component. -/
inductive Item where
  | nowMonday (moment : Nat)
  | originalPerson

/-- Partial prior table for the item. The two entries in a row are the
joint masses of heads and tails with this item. An inaccessible object
has no row, even one of total zero.

For the personal control (§VI), reinterpret the day partition as original
versus duplicate. The first row then describes the original Beauty, who
awakens for either toss. Only the second row concerns the duplicate.
The numerical table is preserved by this relabeling. -/
def row (v : Table) (time : Nat) : Item → Option Odds
  | .nowMonday moment => if time = moment then some v.onMonday else none
  | .originalPerson => some v.onMonday

/-- Minimal precondition for obtaining this particular answer by restriction
to the newly learned item in the earlier domain. This checks no normative
claim about whether the item is the whole evidence. -/
def ByRestriction (v : Table) (time : Nat) (item : Item) (later : Odds) : Prop :=
  ∃ prior : Odds, row v time item = some prior ∧ later.Same prior

/-- The object indexed by the second moment is absent at the first on this reading. -/
theorem indexical_barrier {early late : Nat} (elapsed : early < late) :
    row w early (.nowMonday late) = none ∧
    ¬ByRestriction w early (.nowMonday late) after := by
  simp [ByRestriction,row,Nat.ne_of_lt elapsed]

/-- A truth assignment on the two days in one awakening. Both possible
moments of consultation lie within that awakening, before a date change.
The same alternatives and the same answer on each survive the delay. -/
inductive Day where
  | monday
  | tuesday

def todayMonday (_moment : Nat) : Day → Prop
  | .monday => True
  | .tuesday => False

/-- A rival bridge allows an earlier item with the same extension to
stand in for the later one. This is an interpreter's comparison. -/
def ByProxy (v : Table) (early late : Nat) (later : Odds) : Prop :=
  ∃ t, todayMonday t = todayMonday late ∧ ByRestriction v early (.nowMonday t) later

/-- The rival bridge recovers exactly the original equation for this
within-awakening model. The earlier object itself supplies the proxy. -/
theorem proxy_iff (early late : Nat) :
    ByProxy w early late after ↔ w.Update after := by
  constructor
  · rintro ⟨t,_,prior,h,u⟩
    by_cases e : early = t
    · simp [row,e] at h
      subst prior
      exact u
    simp [row,e] at h
  exact fun u => ⟨early,rfl,w.onMonday,by simp [row],u⟩

/-- Even agreement at every alternative does not identify the two items
of belief on Pust's reading (note 12). Where the arithmetic works, the
proxy and the requirement of an identical object give different results. -/
theorem same_day {early late : Nat} (elapsed : early < late) (u : w.Update after) :
    todayMonday early = todayMonday late ∧
    todayMonday early .monday ∧ ¬todayMonday late .tuesday ∧
    Item.nowMonday early ≠ Item.nowMonday late ∧
    ByProxy w early late after ∧ ¬ByRestriction w early (.nowMonday late) after := by
  refine ⟨rfl,trivial,id,?_,(proxy_iff _ _).mpr u,(indexical_barrier elapsed).2⟩
  intro h
  exact Nat.ne_of_lt elapsed (Item.nowMonday.inj h)

/-- The enduring-person reading leaves the conditionalization equation
available exactly when the numerical update holds. -/
theorem personal_iff (time : Nat) :
    ByRestriction w time .originalPerson after ↔ w.Update after := by
  simp [ByRestriction,row,Table.Update]

/-- Eq. (3) can hold numerically even while the temporal route is blocked.
With the same numbers, the personal control has a row in both domains.
No future-toss premise for the duplicate case is assumed. -/
theorem coincidence :
    ∃ (v : Table) (later : Odds), v.Protocol ∧ v.awake.Has 1 2 ∧
      later.Has 2 3 ∧ v.Update later ∧
      ByRestriction v 0 (.nowMonday 0) later ∧
      ¬ByRestriction v 0 (.nowMonday 1) later ∧
      ByRestriction v 0 .originalPerson later := by
  obtain ⟨v,s,later,e,fair,news,inertia,p,sym,u,_⟩ := Lewis.possible
  obtain ⟨first,second⟩ := half_then_two_thirds fair news inertia p sym u
  exact ⟨v,later,p,first,second,u,⟨v.onMonday,rfl,u⟩,
    (indexical_barrier (by decide : 0 < 1)).2,(personal_iff _).mpr u⟩

end Philosophy.Epistemology.SleepingBeauty.Pust
end
