module

public import Philosophy.Arguments.Miracles.Readings
public import Philosophy.Arguments.Miracles.Comparison

/-!
# Hume — Miracles and testimony

Apply the product rule only across draws independent under each hypothesis.
-/

@[expose] public section
namespace Philosophy.Arguments.Miracles

namespace Revision

open Reconstruction Comparison

-- n counts additional witnesses after the first.
def mixed (k : Fin 21) (n : Nat) : Channel where
  slots := 20 * 10^(n+1)
  hit := 20 * 9^(n+1)
  alarm := 20-k.val + k.val * 10^n
  positive := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  boundedHit := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  boundedAlarm := by
    have l := Nat.mul_le_mul_right (10^n) (show k.val ≤ 20 by omega)
    have p : 0 < 10^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem marginal (k : Fin 21) :
    (mixed k 0).alarm = 20 ∧ (mixed k 0).hit = 180 ∧ (mixed k 0).slots = 200 := by
  simp [mixed]
  omega

theorem pooled (_k : Fin 21) :
    post 1 95 (pool usual 3) ∧ Rarer 1 95 (pool usual 3) :=
  ⟨Comparison.first.2.2.2.2.2.2.2.1.mpr True.intro,
    by unfold Rarer; decide⟩

theorem boundary (k : Fin 21) :
    (post 1 95 (mixed k 2) ↔ k.val ≤ 1) ∧
    (Rarer 1 95 (mixed k 2) ↔ k.val ≤ 1) := by
  simp only [post,maxim,mixed,Rarer]
  omega

theorem results :
    post 1 95 (mixed 1 2) ∧ ¬ post 1 95 (mixed 10 2) := by
  unfold post Credible reported
  decide

theorem returned (p q n : Nat) :
    (post p q (mixed 0 n) ↔ post p q (pool usual (n+1))) ∧
    (Rarer p q (mixed 0 n) ↔ Rarer p q (pool usual (n+1))) := by
  simp [post,maxim,mixed,pool,usual,Rarer]
  constructor
  · rw [Nat.mul_comm 20,← Nat.mul_assoc]; omega
  · rw [Nat.mul_comm 20 (10^(n+1)),← Nat.mul_assoc]; omega

theorem late (n : Nat) (k : Fin 21) (influence : 0 < k.val) :
    ¬ post 1 95 (mixed k (7+n)) := by
  have l : 20 * 9^(7+n+1) ≤ 95 * 10^(7+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [← Nat.add_assoc,Nat.pow_succ 9,Nat.pow_succ 10]
      omega
  have base := Nat.mul_le_mul_right (10^(7+n)) (show 1 ≤ k.val from influence)
  rw [post,maxim]
  simp only [mixed]
  omega

theorem disagreement :
    post 1 95 (mixed 1 6) ∧ ¬ post 1 95 (mixed 1 7) ∧ Rarer 1 95 (mixed 1 7) := by
  unfold post Credible reported Rarer
  decide

theorem groups :
    ¬ post 1 95 (mixed 1 1) ∧ post 1 95 (mixed 1 3) ∧
    ¬ post 1 95 (mixed 1 7) ∧ post 1 95 (pool (mixed 1 3) 2) := by
  unfold post Credible reported
  decide

theorem many_groups (n : Nat) (h : 1019 * 95 < n) :
    post 1 95 (pool (mixed 1 3) n) :=
  (Comparison.eventual _ _ _ _ (by decide) (by decide) h).1

end Revision

end Philosophy.Arguments.Miracles
end
