module

public import Philosophy.Epistemology.SleepingBeauty.Elga

/-!
# David Lewis, Sleeping Beauty: reply to Elga

Analysis 61 (2001), §§2–5. Preserve Elga's three live possibilities,
restricted indifference and numerical update. Replace the verdict licensed
by a future fair toss with the earlier Sunday verdict and a constraint on
what can change it. The relevant centered evidence in L1 is the fact of
being at one of the experimental awakenings, before hearing which day it is.
-/

@[expose] public section
namespace Philosophy.Epistemology.SleepingBeauty.Lewis

variable {w : Table} {after sunday : Odds}

/-- The evidence premises are inputs. The shared absence of relevant
uncentered news leaves the relevance of the awakening itself open. -/
structure Evidence where
  uncentered : Prop
  centered : Prop

/-- Lewis's L1 restricted to the transition from Sunday to awakening.
Credence change would require relevant news, and awakening is irrelevant. -/
def Inertia (e : Evidence) (sunday : Odds) (w : Table) : Prop :=
  (¬w.awake.Same sunday → e.uncentered ∨ e.centered) ∧ ¬e.centered

theorem retains {e : Evidence} (fair : sunday.Has 1 2)
    (noNews : ¬e.uncentered) (inertia : Inertia e sunday w) :
    w.awake.Has 1 2 := by
  have same : w.awake.Same sunday := Classical.byContradiction fun h =>
    (inertia.1 h).elim noNews inertia.2
  exact Odds.transport same fair

/-- The forward use of the very restriction from which Elga argued backward. -/
theorem two_thirds (protocol : w.Protocol) (symmetry : w.Symmetry)
    (update : w.Update after) (half : w.awake.Has 1 2) :
    after.Has 2 3 := by
  rw [Elga.restriction update]
  have absent := protocol.1
  unfold Table.Symmetry at symmetry
  simp only [Table.awake, Odds.Has, Odds.total] at half
  omega

/-- L2 and L6. The Sunday value is preserved under L1 before updating. -/
theorem half_then_two_thirds {e : Evidence}
    (fair : sunday.Has 1 2) (noNews : ¬e.uncentered) (inertia : Inertia e sunday w)
    (protocol : w.Protocol) (symmetry : w.Symmetry) (update : w.Update after) :
    w.awake.Has 1 2 ∧ after.Has 2 3 := by
  have half := retains fair noNews inertia
  exact ⟨half,two_thirds protocol symmetry update half⟩

/-- Exact increase by one sixth, comparing probabilities on distinct scales. -/
def GainsSixth (before after : Odds) : Prop :=
  0 < before.total ∧ 0 < after.total ∧
  6 * after.yes * before.total = 6 * before.yes * after.total + before.total * after.total

theorem gain {before : Odds} {n : Nat}
    (h : before.Has n 6) (k : after.Has (n+1) 6) : GainsSixth before after := by
  refine ⟨h.1,k.1,?_⟩
  rw [Nat.mul_comm 6 after.yes,Nat.mul_comm 6 before.yes,k.2.2,h.2.2,
    Nat.add_mul, Nat.one_mul, Nat.add_mul]
  congr 1 <;> ac_rfl

/-- E6 and L7 agree on the amount gained while disagreeing on both endpoints.
The two instances may assign different masses to the same three centers. -/
theorem shared_gain {v : Table} {later : Odds} {e : Evidence}
    (pe : w.Protocol) (se : w.Symmetry) (ue : w.Update after) (future : after.Has 1 2)
    (pl : v.Protocol) (sl : v.Symmetry) (ul : v.Update later)
    (fair : sunday.Has 1 2) (noNews : ¬e.uncentered) (inertia : Inertia e sunday v) :
    w.awake.Has 1 3 ∧ v.awake.Has 1 2 ∧ later.Has 2 3 ∧
      GainsSixth w.awake after ∧ GainsSixth v.awake later := by
  have a := Elga.one_third pe se ue future
  obtain ⟨b,c⟩ := half_then_two_thirds fair noNews inertia pl sl ul
  refine ⟨a,b,c,gain (n := 2) ?_ ?_,gain (n := 3) ?_ ?_⟩ <;>
    unfold Odds.Has at * <;> omega

/-- A strict rise under restriction, independent of the tails split, the
Sunday prior, or L1. The sign is fixed by which day favors heads more. -/
theorem rise_iff (update : w.Update after) :
    w.awake.yes * after.total < after.yes * w.awake.total ↔
      w.ht * w.tm < w.hm * w.tt := by
  rw [← Nat.mul_lt_mul_right update.2.1]
  have rearrange : after.yes * w.awake.total * w.onMonday.total =
      w.hm * after.total * w.awake.total := by
    rw [Nat.mul_right_comm,update.2.2]
    rfl
  rw [rearrange, Nat.mul_right_comm w.awake.yes, Nat.mul_right_comm w.hm after.total,
    Nat.mul_lt_mul_right update.1]
  simp only [Table.awake, Table.onMonday, Odds.total,Nat.add_mul,Nat.mul_add,
    Nat.mul_comm w.ht w.hm]
  omega

/-- Joint consistency of the earlier verdict, L1 and the shared premises. -/
theorem possible :
    ∃ (w : Table) (sunday after : Odds) (e : Evidence),
      sunday.Has 1 2 ∧ ¬e.uncentered ∧ Inertia e sunday w ∧
      w.Protocol ∧ w.Symmetry ∧ w.Update after ∧ 0 < w.hm ∧ 0 < w.tm ∧ 0 < w.tt := by
  refine ⟨⟨2,1,0,1⟩,⟨1,1⟩,⟨4,2⟩,⟨False,False⟩,?_⟩
  simp [Inertia,Table.Protocol, Table.OpenDays, Table.Update, Odds.Same, Odds.Has, Odds.total,
    Table.onMonday, Table.onTuesday, Table.awake, Table.Symmetry]

/-- Absence of relevant uncentered news alone permits Elga's answer.
The change principle holds here because centered news is counted as relevant. -/
theorem without_irrelevance :
    ∃ (w : Table) (sunday after : Odds) (e : Evidence),
      sunday.Has 1 2 ∧ ¬e.uncentered ∧
      (¬w.awake.Same sunday → e.uncentered ∨ e.centered) ∧
      w.Protocol ∧ w.Symmetry ∧ w.Update after ∧
      ¬w.awake.Has 1 2 ∧ after.Has 1 2 := by
  refine ⟨⟨1,1,0,1⟩,⟨1,1⟩,⟨1,1⟩,⟨False,True⟩,?_⟩
  simp [Table.Protocol, Table.OpenDays, Table.Update, Odds.Same, Odds.Has, Odds.total,
    Table.onMonday, Table.onTuesday, Table.awake, Table.Symmetry]

end Philosophy.Epistemology.SleepingBeauty.Lewis
end
