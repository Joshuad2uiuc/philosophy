module

public import Philosophy.Arguments.SleepingBeauty.Reconstruction

/-!
# Elga and Lewis — Sleeping Beauty

Does the predicted future credence satisfy Reflection for the specified way of locating Beauty?
-/

@[expose] public section
namespace Philosophy.Arguments.SleepingBeauty

namespace Comparison

open Reconstruction
abbrev Report := Centers
def balanced (w : Centers) (f : Report) :=
  w.hm*f.hm+w.tm*f.tm+w.tt*f.tt = 6*w.hm

def byDay (w : Centers) (f : Report) :=
  balanced ⟨w.hm,w.tm,0⟩ f ∧ balanced ⟨0,0,w.tt⟩ f
def retain (w : Centers) (f : Report) (k : Nat) : Centers :=
  ⟨if f.hm = k then w.hm else 0, if f.tm = k then w.tm else 0,
    if f.tt = k then w.tt else 0⟩
def calibrated (w : Centers) (f : Report) := ∀ k, balanced (retain w f k) f

theorem finite (w : Centers) (f : Report) :
    calibrated w f ↔ balanced (retain w f f.hm) f ∧
      balanced (retain w f f.tm) f ∧ balanced (retain w f f.tt) f := by
  constructor
  · exact fun h => ⟨h _,h _,h _⟩
  · rintro ⟨a,b,c⟩ k
    by_cases e : f.hm = k
    · rwa [← e]
    by_cases d : f.tm = k
    · rwa [← d]
    by_cases g : f.tt = k
    · rwa [← g]
    simp [retain,e,d,g,balanced]

theorem average (w : Centers) (f : Report) (h : calibrated w f) :
    balanced w f := by
  obtain ⟨a,b,c⟩ := (finite _ _).mp h
  by_cases e : f.hm = f.tm <;> by_cases d : f.hm = f.tt <;> by_cases g : f.tm = f.tt <;>
    simp [balanced,retain,e,d,g,eq_comm] at * <;> omega

def first : Centers := ⟨1,1,0⟩
def every : Centers := ⟨1,1,1⟩
def trial : Centers := ⟨2,1,1⟩
def same (k : Nat) : Report := ⟨k,k,k⟩
def offset : Report := ⟨4,2,0⟩

theorem predictions :
    TailsIndifference every ∧ Monday every 1 1 ∧ Awake every 1 2 ∧
    TailsIndifference trial ∧ Awake trial 1 1 ∧ Monday trial 2 1 ∧
    ¬∃ c, TailsIndifference c ∧ Monday c 1 1 ∧ Awake c 1 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,minimal_conflict.1⟩ <;>
    simp [TailsIndifference, Monday, Awake, every, trial, SameShare]

def exercise (check : Centers → Report → Prop) (pool offsetCase : Prop) :=
    ¬check first (same 2) ∧ check first (same 3) ∧ ¬check first (same 4) ∧
    (check every (same 2) ↔ pool) ∧ ¬check trial (same 2) ∧
    check trial ⟨4,4,0⟩ ∧ check every ⟨3,3,0⟩ ∧ (check first offset ↔ offsetCase)

theorem coarse : exercise balanced True True := by
  simp [exercise,balanced,first,every,trial,same,offset]
theorem calendar : exercise byDay False True := by
  simp [exercise,byDay,balanced,first,every,trial,same,offset]

theorem value : exercise calibrated True False := by
  simp [exercise,finite,balanced,retain,first,every,trial,same,offset]

theorem single_answer (w : Centers) (k : Nat) :
    calibrated w (same k) ↔ balanced w (same k) := by
  simp [finite,retain,same]

theorem offsets (x y : Nat) :
    (balanced first ⟨x,y,0⟩ ↔ x+y = 6) ∧
    (calibrated first ⟨x,y,0⟩ ↔ (x = 3 ∧ y = 3) ∨ (x = 6 ∧ y = 0)) := by
  constructor
  · simp [balanced,first]
  · by_cases e : x = y
    · subst y
      simp [finite,balanced,retain,first]
      split <;> omega
    · simp [finite,balanced,retain,first,e,Ne.symm e]
      split <;> split <;> omega

theorem one_positive (w : Centers) (f : Report) :
    calibrated w f ↔ balanced w f ∧ (0 < w.tm → f.tm = 0 ∨ f.tm = f.hm) ∧
                                   (0 < w.tt → f.tt = 0 ∨ f.tt = f.hm) := by
  constructor
  · intro h
    refine ⟨average _ _ h,?_,?_⟩
    · intro m
      by_cases e : f.tm = f.hm
      · exact .inr e
      have k := h f.tm
      simp [balanced,retain,Ne.symm e] at k
      exact .inl ((Nat.mul_eq_zero.mp k.1).resolve_left (Nat.ne_of_gt m))
    · intro m
      by_cases e : f.tt = f.hm
      · exact .inr e
      have k := h f.tt
      simp [balanced,retain,Ne.symm e] at k
      exact .inl ((Nat.mul_eq_zero.mp k.2).resolve_left (Nat.ne_of_gt m))
  · rintro ⟨h,m,t⟩ k
    have tail (u x : Nat) (g : 0 < u → x = 0 ∨ x = f.hm) :
        (if x = k then u else 0) * x = if f.hm = k then u*x else 0 := by
      by_cases j : 0 < u
      · rcases g j with rfl|rfl
        · simp
        · split <;> simp [*]
      · have n : u = 0 := by omega
        simp [n]
    unfold balanced at h ⊢
    simp only [retain,tail _ _ m,tail _ _ t]
    split
    · exact h
    · simp

def sub (v w : Centers) := v.hm ≤ w.hm ∧ v.tm ≤ w.tm ∧ v.tt ≤ w.tt
theorem invitation {w : Centers} {f : Report} (good : calibrated w f)
    (v : Centers) (leave : sub v w) : calibrated v f ↔ balanced v f := by
  have h := (one_positive _ _).mp good
  exact ⟨average _ _,fun b => (one_positive _ _).mpr ⟨b,
    fun p => h.2.1 (Nat.lt_of_lt_of_le p leave.2.1),
    fun p => h.2.2 (Nat.lt_of_lt_of_le p leave.2.2)⟩⟩

theorem sample :
    let full := Centers.mk 2 2 2
    let selected := Centers.mk 1 2 0
    let monday := Centers.mk 2 2 0
    sub selected full ∧ sub monday full ∧
    calibrated full (same 2) ∧ calibrated selected (same 2) ∧
    ¬calibrated monday (same 2) ∧ calibrated full ⟨3,3,0⟩ ∧
    ¬calibrated selected ⟨3,3,0⟩ ∧ calibrated monday ⟨3,3,0⟩ := by
  simp [sub,finite,balanced,retain,same]

end Comparison

end Philosophy.Arguments.SleepingBeauty
end
