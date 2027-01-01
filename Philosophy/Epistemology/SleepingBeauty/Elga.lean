module

public import Init

/-!
# Adam Elga, Self-locating belief and the Sleeping Beauty problem

Analysis 60 (2000), §2, pp. 144–145. Work in the version where the fair
toss is still to come. Its relevance to other timings is a further premise.
A finite table assigns nonnegative masses at awakening. These represent
rational credences up to a common scale, without asserting that awakenings
are sampled uniformly. The later credence has its own scale. All reasoning
is ordinary Lean implication about these tables.

Lewis (2001), §§2–3, makes the shared conditionalization step explicit.
The distinction between an equation and a license for applying it matters
in Pust (2012), §I.
-/

@[expose] public section
namespace Philosophy.Epistemology.SleepingBeauty

/-- Weights in favor of an event and of its complement, respectively. -/
structure Odds where
  yes : Nat
  no : Nat

namespace Odds

def total (a : Odds) := a.yes + a.no

/-- Exact equality to the fraction n/d. A null event space has no such value. -/
def Has (a : Odds) (n d : Nat) : Prop :=
  0 < a.total ∧ 0 < d ∧ a.yes * d = n * a.total

/-- The same probability, allowing distinct units of mass. -/
def Same (a b : Odds) : Prop := a.Has b.yes b.total

theorem same_refl {a : Odds} (h : 0 < a.total) : a.Same a := ⟨h,h,rfl⟩

theorem same_symm {a b : Odds} (h : a.Same b) : b.Same a :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem transport {a b : Odds} {n d : Nat} (h : a.Same b) (k : b.Has n d) :
    a.Has n d := by
  refine ⟨h.1,k.2.1,Nat.eq_of_mul_eq_mul_right h.2.1 ?_⟩
  calc
    a.yes * d * b.total = a.yes * b.total * d := by ac_rfl
    _ = b.yes * a.total * d := by rw [h.2.2]
    _ = b.yes * d * a.total := by ac_rfl
    _ = n * a.total * b.total := by rw [k.2.2]; ac_rfl

theorem same_iff {a b : Odds} (h : a.Same b) (n d : Nat) :
    a.Has n d ↔ b.Has n d := ⟨transport (same_symm h),transport h⟩

end Odds

/-- The four intersections of day and coin result in the awakening prior.
The experimental protocol excludes the heads-Tuesday cell. Keeping the
cell in the language allows a direct check of that assumption. -/
structure Table where
  hm : Nat
  tm : Nat
  ht : Nat
  tt : Nat

namespace Table

variable (w : Table)

def awake : Odds := ⟨w.hm + w.ht, w.tm + w.tt⟩
def onMonday : Odds := ⟨w.hm, w.tm⟩
def onTuesday : Odds := ⟨w.ht, w.tt⟩
def daysGivenTails : Odds := ⟨w.tm, w.tt⟩

/-- Both days have positive mass, equivalently Monday is strictly between 0 and 1. -/
def OpenDays : Prop := 0 < w.onMonday.total ∧ 0 < w.onTuesday.total

/-- Protocol plus live uncertainty about the day. -/
def Protocol : Prop := w.ht = 0 ∧ w.OpenDays

/-- Restricted indifference between the two centers in the tails world. -/
def Symmetry : Prop := w.tm = w.tt

/-- The numerical update equation for heads after the Monday announcement. -/
def Update (after : Odds) : Prop := after.Same w.onMonday

end Table

namespace Elga
variable {w : Table} {after : Odds}

/-- Elga first considers learning tails. Recover the shared symmetry
from conditionalization and equal credence in the two remaining locations. -/
theorem tails_indifference {days : Odds}
    (learn : days.Same w.daysGivenTails) (indifferent : days.Has 1 2) :
    w.Symmetry := by
  have k := ((Odds.same_iff learn 1 2).mp indifferent).2.2
  simp only [Table.daysGivenTails, Odds.total] at k
  unfold Table.Symmetry
  omega

/-- For any proposed later answer, express the update in the original
Monday cells. No prior on Sunday or symmetry of the tails cells is used. -/
theorem restriction (update : w.Update after) (n d : Nat) :
    after.Has n d ↔ 0 < d ∧ w.hm * d = n * (w.hm + w.tm) := by
  rw [Odds.same_iff update]
  exact ⟨And.right,fun k => ⟨update.2.1,k⟩⟩

/-- The later fair-coin verdict does work only in conjunction with the update. -/
theorem monday_balance (update : w.Update after) :
    after.Has 1 2 ↔ w.hm = w.tm := by
  rw [restriction update]
  omega

/-- The argument from the later verdict to the earlier one. -/
theorem one_third (protocol : w.Protocol) (symmetry : w.Symmetry)
    (update : w.Update after) (future : after.Has 1 2) :
    w.awake.Has 1 3 := by
  have same := (monday_balance update).mp future
  obtain ⟨absent,live,_⟩ := protocol
  unfold Table.Symmetry at symmetry
  simp only [Table.awake, Table.onMonday, Odds.Has, Odds.total] at live ⊢
  omega

/-- A realization with all three centers live and different units after learning. -/
theorem possible :
    ∃ (w : Table) (after days : Odds),
      w.Protocol ∧ days.Same w.daysGivenTails ∧ days.Has 1 2 ∧
      w.Update after ∧ after.Has 1 2 ∧ 0 < w.hm ∧ 0 < w.tm ∧ 0 < w.tt := by
  exact ⟨⟨1,1,0,1⟩,⟨3,3⟩,⟨2,2⟩,by
    simp [Table.Protocol, Table.OpenDays, Table.Update, Odds.Same, Odds.Has, Odds.total,
      Table.onMonday, Table.onTuesday, Table.daysGivenTails]⟩

/-- A skewed tails split defeats the conclusion even with the Monday update. -/
theorem without_symmetry :
    ∃ (w : Table) (after : Odds), w.Protocol ∧ w.Update after ∧
      after.Has 1 2 ∧ ¬w.Symmetry ∧ ¬w.awake.Has 1 3 := by
  exact ⟨⟨1,1,0,2⟩,⟨1,1⟩,by
    simp [Table.Protocol, Table.OpenDays, Table.Update, Odds.Same, Odds.Has, Odds.total,
      Table.onMonday, Table.onTuesday, Table.Symmetry, Table.awake]⟩

end Elga
end Philosophy.Epistemology.SleepingBeauty
end
