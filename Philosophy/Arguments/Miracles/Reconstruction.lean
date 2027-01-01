module

public import Std

/-!
# Hume — Miracles and testimony

Can enough people agreeing about a miracle overcome a very low initial probability?
-/

@[expose] public section
namespace Philosophy.Arguments.Miracles

namespace Reconstruction

/-- Prior weights p and q represent a claim and its complement.
    Each hypothesis has the same number of equally weighted report slots. -/
structure Channel where
  slots : Nat
  hit : Nat
  alarm : Nat
  boundedHit : hit ≤ slots
  boundedAlarm : alarm ≤ slots
  positive : 0 < slots

structure Mass where
  yes : Nat
  no : Nat

def Credible (m : Mass) : Prop := 2 * m.yes > m.yes + m.no

def reported (p q : Nat) (c : Channel) : Mass := ⟨p*c.hit, q*c.alarm⟩

def Rarer (p q : Nat) (c : Channel) : Prop := c.alarm * (p + q) < p * c.slots

theorem majority (m : Mass) : Credible m ↔ m.no < m.yes := by
  unfold Credible
  omega

theorem maxim (p q : Nat) (c : Channel) :
    Credible (reported p q c) ↔ q * c.alarm < p * c.hit :=
  majority _

/-- For a positive prior on the claim, an observed report raises its
    probability exactly if the hit rate exceeds the false-alarm rate. -/
theorem confirms (p q : Nat) (c : Channel) (hp : 0 < p) (hq : 0 < q) :
    p * ((reported p q c).yes + (reported p q c).no) <
      (p+q) * (reported p q c).yes ↔ c.alarm < c.hit := by
  change p * (p*c.hit + q*c.alarm) < (p+q) * (p*c.hit) ↔ _
  rw [Nat.mul_add, Nat.add_mul, Nat.add_lt_add_iff_left, ← Nat.mul_assoc,
      ← Nat.mul_assoc, Nat.mul_comm q p]
  exact Nat.mul_lt_mul_left (Nat.mul_pos hp hq)

def strong : Channel := ⟨1000, 990, 105, by decide, by decide, by decide⟩
def feeble : Channel := ⟨1000, 10, 9, by decide, by decide, by decide⟩

theorem rival_readings :
    (Credible (reported 1 9 strong) ∧ ¬ Rarer 1 9 strong) ∧
    (Rarer 1 99 feeble ∧ ¬ Credible (reported 1 99 feeble)) ∧
    strong.alarm < strong.hit ∧ feeble.alarm < feeble.hit := by
  unfold Credible reported Rarer strong feeble
  decide

/-- Positive reports from conditionally independent sources filter
    the surviving mass on each side separately. -/
def series (m : Mass) (c : Channel) : Nat → Mass
  | 0 => m
  | n+1 => reported (series m c n).yes (series m c n).no c

theorem product_rule (p q : Nat) (c : Channel) (n : Nat) :
    series ⟨p,q⟩ c n = ⟨p*c.hit^n, q*c.alarm^n⟩ := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp only [series, ih, reported, Nat.pow_succ, Nat.mul_assoc]

theorem series_threshold (p q : Nat) (c : Channel) (n : Nat) :
    Credible (series ⟨p,q⟩ c n) ↔ q*c.alarm^n < p*c.hit^n := by
  rw [product_rule]
  exact majority _

theorem linear_bound (f h : Nat) (better : f < h) (n : Nat) :
    n * f^n ≤ f * h^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (n+1)*f^(n+1) = (n*f^n)*f + f*f^n := by
        rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (f^n) f]
      _ ≤ (f*h^n)*f + f*h^n := Nat.add_le_add (Nat.mul_le_mul_right _ ih)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt better) _))
      _ = (f*h^n)*(f+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ (f*h^n)*h := Nat.mul_le_mul_left _ better
      _ = f*h^(n+1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- A conservative sufficient number of positive reports, not a sharp cutoff. -/
theorem eventually (p q : Nat) (c : Channel) (hp : 0 < p) (info : c.alarm < c.hit)
    (n : Nat) (many : c.alarm*q < n) : Credible (series ⟨p,q⟩ c n) := by
  apply (series_threshold _ _ _ _).mpr
  have enough : c.hit^n ≤ p*c.hit^n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (c.hit^n) hp
  apply Nat.lt_of_lt_of_le _ enough
  by_cases z : c.alarm = 0
  · rw [z, Nat.zero_pow (by omega : 0 < n), Nat.mul_zero]
    exact Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) info)
  have bound : c.alarm * (q*c.alarm^n) < c.alarm * c.hit^n := by
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right many
      (Nat.pow_pos (Nat.pos_of_ne_zero z))) (linear_bound _ _ info n)
  exact Nat.lt_of_mul_lt_mul_left bound

theorem uninformative (p q : Nat) (c : Channel) (skeptic : p ≤ q)
    (bad : c.hit ≤ c.alarm) (n : Nat) : ¬ Credible (series ⟨p,q⟩ c n) :=
  fun h => Nat.not_lt.mpr (Nat.mul_le_mul skeptic (Nat.pow_le_pow_left bad n))
    ((series_threshold p q c n).mp h)

theorem zero_prior (q : Nat) (c : Channel) (n : Nat) :
    ¬ Credible (series ⟨0,q⟩ c n) := by
  rw [series_threshold, Nat.zero_mul]
  exact Nat.not_lt_zero _

theorem still_fallible (p q : Nat) (c : Channel) (hq : 0 < q) (risk : 0 < c.alarm)
    (n : Nat) : 0 < (series ⟨p,q⟩ c n).no := by
  rw [product_rule]
  exact Nat.mul_pos hq (Nat.pow_pos risk)

theorem persists (p q : Nat) (c : Channel) (info : c.alarm < c.hit)
    (n : Nat) (win : Credible (series ⟨p,q⟩ c n)) :
    Credible (series ⟨p,q⟩ c (n+1)) := by
  rw [series_threshold] at win ⊢
  rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt info))
    (Nat.mul_lt_mul_of_pos_right win (Nat.lt_of_le_of_lt (Nat.zero_le _) info))

/-- n+1 reports. Shared-source weight r, independent-source weight s.
    Unused draws in the shared branch contribute the padding factor d^n. -/
def block (r s d a n : Nat) : Nat := (r*a)*d^n + s*a^(n+1)

def mixture (p q : Nat) (c : Channel) (r s n : Nat) : Mass :=
  ⟨p * block r s c.slots c.hit n, q * block r s c.slots c.alarm n⟩

theorem first_report (p q : Nat) (c : Channel) (r s : Nat) (weight : 0 < r+s) :
    Credible (mixture p q c r s 0) ↔ Credible (reported p q c) := by
  rw [majority, maxim]
  simp only [mixture, block, Nat.zero_add, Nat.pow_zero, Nat.pow_one, Nat.mul_one, ← Nat.add_mul]
  rw [Nat.mul_left_comm q, Nat.mul_left_comm p]
  exact Nat.mul_lt_mul_left weight

theorem common_source_bound (p q : Nat) (c : Channel) (r s : Nat)
    (limit : p * (r*c.hit + s*c.slots) ≤ q * (r*c.alarm)) (n : Nat) :
    ¬ Credible (mixture p q c r s n) := by
  have top : block r s c.slots c.hit n ≤ (r*c.hit + s*c.slots)*c.slots^n := by
    unfold block
    rw [Nat.add_mul, Nat.mul_assoc s, ← Nat.pow_succ']
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left c.boundedHit _)) _
  rw [majority, Nat.not_lt]
  change p * block _ _ _ _ _ ≤ q * block _ _ _ _ _
  calc
    _ ≤ p*((r*c.hit + s*c.slots)*c.slots^n) := Nat.mul_le_mul_left p top
    _ = p*(r*c.hit + s*c.slots)*c.slots^n := (Nat.mul_assoc _ _ _).symm
    _ ≤ q*(r*c.alarm)*c.slots^n := Nat.mul_le_mul_right _ limit
    _ = q*((r*c.alarm)*c.slots^n) := Nat.mul_assoc _ _ _
    _ ≤ q * block r s c.slots c.alarm n := Nat.mul_le_mul_left q (Nat.le_add_right _ _)

def witness : Channel := ⟨10, 9, 1, by decide, by decide, by decide⟩

theorem five_reports :
    ¬ Credible (series ⟨1,9999⟩ witness 4) ∧
    Credible (series ⟨1,9999⟩ witness 5) ∧
    ∀ n, ¬ Credible (mixture 1 9999 witness 1 99 n) := by
  rw [series_threshold, series_threshold]
  exact ⟨by decide, by decide, common_source_bound _ _ _ _ _ (by decide)⟩

end Reconstruction

end Philosophy.Arguments.Miracles
end
