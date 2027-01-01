module

public import Philosophy.Arguments.HappinessOfFish.Readings
public import Philosophy.Arguments.HappinessOfFish.Comparison

/-!
# Zhuangzi and Huizi — The happiness of fish

Use a sign of ease only where the available checks exclude withdrawal in the relevant
alternatives.
-/

@[expose] public section
namespace Philosophy.Arguments.HappinessOfFish

namespace Revision

open Comparison Reconstruction

inductive Cause where
  | play | flee | bait
  deriving DecidableEq
open Cause

-- The three alternatives agree on outward motion and human enjoyment.
def outward (_ : Cause) : River := scene
def actual (c : Cause) : River := same ⟨c == play,true,c == play⟩
def visible (c : Cause) :=
  (view unrestricted qualifies (outward c), law (actual c))

theorem motion (_check : Bool) :
    K visible (fun c => qualifies (outward c)) play :=
  fun _ _ => rfl

theorem security (c : Cause) : law (actual c) := by
  intro i h
  exact h.1

theorem same_signal (c : Cause) : visible c = visible play := by
  simp [visible,outward,security]

theorem guarded (_check : Bool) :
    ¬ K visible (fun c => qualifies (actual c)) play ∧
    ¬ K visible (fun c => analogy (actual c)) play :=
  by
    constructor
    · intro h
      have bad := h flee (same_signal _)
      contradiction
    · intro h
      have bad := (h flee (same_signal _)).1.1
      contradiction

def returns : Cause → Bool | flee => false | _ => true
def lure : Cause → Bool | bait => true | _ => false

def see (back control : Bool) (c : Cause) :=
  (visible c,back && returns c,control && lure c)

theorem diagnosis (b k : Bool) :
    K (see b k) (fun c => qualifies (actual c)) play ↔ b = true ∧ k = true := by
  constructor
  · intro h
    constructor
    · cases b
      · have bad := h flee (by simp [see,same_signal,returns,lure])
        contradiction
      · rfl
    · cases k
      · have bad := h bait (by simp [see,same_signal,returns,lure])
        contradiction
      · rfl
  · rintro ⟨rfl,rfl⟩ c h
    cases c <;> first | rfl | simp [see,returns,lure] at h

theorem returned (b k : Bool)
    (h : K (see b k) (fun c => qualifies (actual c)) play) :
    K (see b k) (fun c => feels (actual c)) play := by
  intro c u
  have a : analogy (actual c) := ⟨⟨h c u,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  exact factive _ _ _ ((Comparison.instance_test unrestricted).2.1 (actual c)
    True.intro ⟨a,security c⟩)

-- Vary the link to felt joy without changing what counts as play.
def pool (p : Cause × Bool) := same ⟨p.1 == play,true,p.2⟩
def watch (p : Cause × Bool) := (returns p.1,lure p.1)
def informed (p : Cause × Bool) := (watch p,law (pool p))

theorem joy :
    K watch (fun p => qualifies (pool p)) (play,true) ∧
    ¬ K watch (fun p => feels (pool p)) (play,true) ∧
    K informed (fun p => feels (pool p)) (play,true) := by
  have trial : K watch (fun p => qualifies (pool p)) (play,true) := by
    rintro ⟨c,b⟩ h
    cases c <;> first | rfl | simp [watch,returns,lure] at h
  refine ⟨trial,?_,?_⟩
  · intro h
    have bad := h (play,false) rfl
    contradiction
  · intro p h
    have l : law (pool p) = law (pool (play,true)) := congrArg Prod.snd h
    have ok : law (pool p) := l.symm ▸ (show law (pool (play,true)) from fun _ _ => rfl)
    exact ok 0 ⟨trial p (congrArg Prod.fst h),rfl⟩

theorem overreach : qualifies (outward flee) ∧ ¬ qualifies (actual flee) :=
  ⟨rfl,fun e => by cases e⟩

theorem probes :
    K (see true true) (fun c => qualifies (actual c)) play ∧
    ¬ K (see false false) (fun c => qualifies (actual c)) play ∧
    ¬ K (see true false) (fun c => qualifies (actual c)) play :=
  ⟨(diagnosis _ _).mpr ⟨rfl,rfl⟩,fun h => Bool.false_ne_true ((diagnosis _ _).mp h).1,
    fun h => Bool.false_ne_true ((diagnosis _ _).mp h).2⟩

end Revision

end Philosophy.Arguments.HappinessOfFish
end
