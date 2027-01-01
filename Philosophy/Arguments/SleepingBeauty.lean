module

public import Philosophy.Arguments.SleepingBeauty.Readings
public import Philosophy.Arguments.SleepingBeauty.Comparison

/-!
# Elga and Lewis — Sleeping Beauty

Distinguish calibration among speakers from recovering a prior across day and coin
alternatives.
-/

@[expose] public section
namespace Philosophy.Arguments.SleepingBeauty

namespace Revision
open Comparison
open Reconstruction
def total (w : Centers) := w.hm + w.tm + w.tt
def points (w : Centers) (f : Report) := w.hm*f.hm + w.tm*f.tm + w.tt*f.tt
-- s is the mass of silent Heads, k the conditional probability in sixths.
def recovers (w : Centers) (f : Report) (s k target : Nat) :=
  points w f + s*k = target*(total w + s)
def fair (w : Centers) (s : Nat) := 6*(w.hm+s) = 3*(total w+s)

theorem actual_only : balanced every (same 2) ∧ calibrated every (same 2) ∧
    ¬balanced first (same 2) ∧ ¬calibrated first (same 2) ∧
    ¬fair every 0 ∧ fair first 0 := by
  simp only [Comparison.single_answer]
  simp [fair,total,every,first,balanced,same]

theorem slots : recovers every (same 2) 1 6 3 ∧ ¬recovers every (same 2) 0 6 3 ∧
    fair every 1 ∧ recovers every (same 2) 0 6 2 :=
  by simp [recovers,points,total,fair,every,same]

theorem silent (w : Centers) (f : Report) (s : Nat) (h : balanced w f) :
    recovers w f s 6 3 ↔ fair w s := by
  unfold balanced at h
  unfold recovers points fair
  omega

theorem restore (w : Centers) (f : Report) (t : Nat)
    (right : 6*w.hm = t*total w) : recovers w f 0 6 t ↔ balanced w f := by
  simp [recovers,points,balanced,← right]

theorem opposition :
    ¬recovers every (same 3) 1 6 3 ∧ recovers every (same 3) 0 6 3 ∧
    ¬balanced every (same 3) :=
  by simp [recovers,points,total,every,same,balanced]

theorem silent_price (k : Nat) : recovers every (same 2) 1 k 3 ↔ k = 6 := by
  simp [recovers,points,total,every,same]
  omega

theorem prior_conflict :
    TailsIndifference every ∧ Monday every 1 1 ∧ Awake every 1 2 ∧
    ¬∃ c, TailsIndifference c ∧ Monday c 1 1 ∧ Awake c 1 1 :=
  ⟨Comparison.predictions.1,Comparison.predictions.2.1,
    Comparison.predictions.2.2.1,Comparison.predictions.2.2.2.2.2.2⟩

def agreement (w : Centers) (f : Report) (s k : Nat) :=
  points w f + s*k = 6*(w.hm + s)
def grouped (w : Centers) (f : Report) (s k : Nat) :=
  ∀ i, agreement (retain w f i) f (if k = i then s else 0) k

theorem exactness (w : Centers) (f : Report) (s : Nat) :
    (agreement w f s 6 ↔ balanced w f) ∧ (grouped w f s 6 ↔ calibrated w f) := by
  have a : ∀ v m, agreement v f m 6 ↔ balanced v f := by
    intro v m
    unfold agreement points balanced
    omega
  exact ⟨a _ _,forall_congr' (fun i => a _ _)⟩

theorem compensation :
    recovers every (same 3) 1 3 3 ∧ ¬agreement every (same 3) 1 6 ∧
    ¬recovers every (same 2) 1 3 3 := by
  simp [recovers,points,total,every,same,agreement]

def days (m t : Nat) : Centers := ⟨m,m,t⟩

theorem timing (m t : Nat) :
    fair (days m t) t ∧
    (recovers (days m t) (same 2) t 6 3 ↔ m = t) ∧
    (recovers (days m t) (same 2) 0 6 3 ↔ m = 0 ∧ t = 0) := by
  simp [fair,days,recovers,same,points,total]
  omega

theorem offset_test : recovers every offset 1 6 3 ∧ ¬grouped every offset 1 6 := by
  constructor
  · simp [recovers,every,offset,total,points]
  · intro h
    have z := (exactness every offset 1).2.mp h 4
    simp [balanced,every,retain,offset] at z

end Revision

end Philosophy.Arguments.SleepingBeauty
end
