module

import Philosophy.Arguments.Miracles.Reconstruction
import Philosophy.Arguments.Newcomb.Reconstruction
import Philosophy.Arguments.Ravens.Reconstruction
import Philosophy.Arguments.SleepingBeauty.Reconstruction

/-!
# Four uses of finite weights

Reuse the table arithmetic. Which rows denote acts, observed evidence or possible
awakenings depends on the model. All comparisons here use natural weights.
-/

namespace Reuse.Weights
open Philosophy.Arguments
open Newcomb.Reconstruction Ravens.Reconstruction SleepingBeauty.Reconstruction

-- Read an act as H and a full box as E. The same determinant tests whether
-- E confirms H and whether the first row has the greater conditional payoff
-- when the prize is one and there is no bonus.
private def cells (t : Table) : Joint := ⟨t.a, t.b, t.c, t.d⟩

example (t : Table) : FavorsOne t 1 0 ↔ Raises (cells t) := by
  rw [evidential_iff, raises_iff]
  simp [cells]

-- Unit prize, no bonus. Both rows must have positive mass.
example (t : Table) : Tie t 1 0 ↔ SameShare t.a t.b t.c t.d := by
  simp [Tie, conditioned, earn, Table.row, SameShare]

-- A bonus can reverse the decision without changing the evidence.
example : Raises (cells ⟨1, 0, 0, 1⟩) ∧ FavorsBoth ⟨1, 0, 0, 1⟩ 1 2 := by
  unfold Raises cells Joint.good Joint.seen Joint.total FavorsBoth conditioned Table.row earn
  decide

-- Both products are zero, but an unsampled row cannot establish a tie.
example : ¬ Tie ⟨0, 0, 0, 1⟩ 1 0 ∧ ¬ SameShare 0 0 0 1 :=
  ⟨(no_unsupported_choice _ _ _ (.inl rfl)).2.2, empty_conditional _ _⟩

open Miracles.Reconstruction

-- Turn frequencies conditional on a claim and its negation into four joint cells.
private def reports (p q : Nat) (c : Channel) : Joint :=
  ⟨p*c.hit, p*(c.slots-c.hit), q*c.alarm, q*(c.slots-c.alarm)⟩

example (p q : Nat) (c : Channel) (hp : 0 < p) (hq : 0 < q) :
    Raises (reports p q c) ↔ c.alarm < c.hit := by
  rw [raises_iff]
  change p * (c.slots - c.hit) * (q * c.alarm) < p * c.hit * (q * (c.slots - c.alarm)) ↔ _
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm p c.hit q, Nat.mul_lt_mul_left (Nat.mul_pos hp hq)]
  have hit := c.boundedHit
  have alarm := c.boundedAlarm
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm c.hit c.slots]
  have ha := Nat.mul_le_mul_right c.alarm hit
  have hb := Nat.mul_le_mul_left c.hit alarm
  rw [Nat.mul_comm c.hit c.slots] at hb
  have lt : c.slots * c.alarm < c.slots * c.hit ↔ c.alarm < c.hit := Nat.mul_lt_mul_left c.positive
  omega

-- Confirmation can fall short of majority credibility.
example : Raises (reports 1 99 feeble) ∧ ¬ Credible (reported 1 99 feeble) := by
  unfold Raises reports Joint.good Joint.seen Joint.total Credible reported feeble
  decide

end Reuse.Weights
