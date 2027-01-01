module

public import Philosophy.Arguments.Induction.Readings
public import Philosophy.Arguments.Induction.Comparison

/-!
# Hume — Induction

Use eventual success for adoption. When observations have equal relevance, compare their counts
to judge a present tip.
-/

@[expose] public section
namespace Philosophy.Arguments.Induction

namespace Revision

open Reconstruction.Bread Comparison

def votes (w : World) (b : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => votes w b k + if w k = b then 1 else 0

def favors (m : Method) (w : World) (k : Nat) :=
  let b := m.tip w k
  votes w (!b) (k+1) < votes w b (k+1)

def advise (m : Method) (w : World) (k : Nat) := meets m ∧ favors m w k
def rule := exceptionAt 2 last
def recent (i : Nat) := decide (i ≠ 2)
def older (i : Nat) := decide (i ≠ 0)

theorem before :
    meets rule ∧ ¬prompt rule ∧ rule.tip recent 2 = true ∧ rule.tip older 2 = false :=
  ⟨(contrary 2).1,(immediate 2).2.1,rfl,rfl⟩

theorem tests :
    Settles recent ∧ Settles older ∧ advise rule recent 2 ∧ ¬advise rule older 2 := by
  refine ⟨⟨3,?_⟩,⟨1,?_⟩,⟨before.1,?_⟩,fun h => ?_⟩
  · intro i e
    simp [recent]
    omega
  · intro i e
    simp [older]
    omega
  · unfold favors
    decide
  · exact (by unfold favors; decide : ¬favors rule older 2) h.2

theorem homogeneous (w : World) (n : Nat) (h : E n w) :
    advise last w (n+1) ∧ ¬sure Settles n := by
  have vote (b : Bool) (k : Nat) (u : k ≤ n+2) :
      votes w b k = if b then k else 0 := by
    induction k with
    | zero => simp [votes]
    | succ k ih =>
      rw [votes,h _ (by omega),ih (by omega)]
      cases b <;> simp
  refine ⟨⟨limit_last,?_⟩,(grounded n).2.2.2⟩
  simp [favors,last,h (n+1) (by omega),vote _ _ (Nat.le_refl (n+2))]

theorem targets : favors rule recent 2 ∧ ¬favors rule older 2 ∧
    favors (fixed true) recent 2 ∧ ¬advise (fixed true) recent 2 ∧
    ¬favors (fixed true) older 1 := by
  exact ⟨tests.2.2.1.2,by unfold favors; decide,by unfold favors; decide,
    fun h => constant_fails h.1,by unfold favors; decide⟩

def majority : Method where
  tip w k := decide (votes w false (k+1) < votes w true (k+1))
  past w v k h := by
    have e (b : Bool) (i : Nat) (hi : i ≤ k+1) : votes w b i = votes v b i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [votes,votes,h i (by omega),ih (by omega)]
    rw [e _ _ (by omega),e _ _ (by omega)]

theorem majority_works : meets majority := by
  rintro w ⟨d,h⟩
  have f (b : Bool) (k : Nat) :
      votes w b (d+k) = votes w b d + if w d = b then k else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ,votes,ih,h (d+k) (by omega)]
      split <;> omega
  refine ⟨d+votes w (!w d) d,?_⟩
  intro k hk
  simp only [right,majority,h _ (show d ≤ k+1 by omega)]
  rw [show k+1 = d + (k+1-d) by omega,f,f]
  cases e : w d <;> simp [e] at hk ⊢ <;> omega

def endRun (n : Nat) (i : Nat) := decide (i < n)
theorem lag (n : Nat) :
    StableFrom (endRun n) n ∧
    ∀ k, n ≤ k → (majority.tip (endRun n) k = true ↔ k+1 < n+n) := by
  have c (i : Nat) :
      votes (endRun n) true i = min i n ∧ votes (endRun n) false i = i-n := by
    induction i with
    | zero => simp [votes]
    | succ i ih =>
      rw [votes,votes,ih.1,ih.2]
      simp [endRun]
      split <;> split <;> omega
  refine ⟨fun i hi => by simp [endRun, Nat.not_lt.mpr hi],?_⟩
  intro k hk
  simp only [majority,(c _).1,(c _).2,decide_eq_true_eq]
  omega

end Revision

end Philosophy.Arguments.Induction
end
