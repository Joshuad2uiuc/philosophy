module

public import Philosophy.Arguments.SecondWay.Readings
public import Philosophy.Arguments.SecondWay.Comparison

/-!
# Aquinas — The Second Way

Use the requirement of present support. A completed production may leave its effect supported
by the recipient, temporarily or while a stable arrangement endures.
-/

@[expose] public section
namespace Philosophy.Arguments.SecondWay

namespace Revision
open Comparison

open Cause

structure Inputs where
  source : Way
  extra : List Way := []
  required : Way := []
  remaining : Way
  capacity : Nat

-- A state retained through k withdrawals has k units left.
def produced (s : Inputs) (cut : Way) :=
  !(loss matching s.required s.source s.extra cut)
def presentNow (s : Inputs) (stored : Nat) (cut : Way) :=
  produced s cut || (decide (0 < stored) && !cut.any (fun x => s.remaining.contains x))
def next (s : Inputs) (stored : Nat) (cut : Way) :=
  if produced s cut then s.capacity
  else if presentNow s stored cut then stored - 1 else 0

def lost (s : Inputs) (stored : Nat) (cut : Way) :=
  !presentNow s stored cut

theorem scope (s : Inputs) (stored : Nat) (cut : Way) :
    lost s stored cut = false ↔
      (∃ w ∈ s.source :: s.extra, matching s.required s.source w = true ∧
        ∀ x ∈ cut, x ∉ w) ∨
      (0 < stored ∧ ∀ x ∈ cut, x ∉ s.remaining) := by
  rw [← witness]
  simp [lost,presentNow,produced]
  grind

theorem returns (s : Inputs) (cut : Way) :
    lost s 0 cut = loss matching s.required s.source s.extra cut := by
  simp [lost,presentNow,produced]

theorem exhaustion (s : Inputs) (cut : Way) (h : produced s cut = false)
    (safe : ∀ x ∈ cut, x ∉ s.remaining) (n : Nat) :
    (lost s n cut = true ↔ n = 0) ∧ next s n cut = n - 1 := by
  have ok : cut.any (fun x => s.remaining.contains x) = false := by simpa using safe
  unfold lost next presentNow
  rw [ok,h]
  simp
  omega

def air : Inputs := {source := [first,a],remaining := [a],capacity := 0}
def water : Inputs := {source := [flame,b],remaining := [b],capacity := 2}

theorem before :
    loss fixed [] air.source [] [first] = true ∧
    loss fixed [] water.source [] [flame] = true ∧
    loss matching [] air.source [] [first] = true ∧
    loss matching [] water.source [] [flame] = true ∧
    produced air [] = true ∧ produced water [] = true := by decide

theorem withdrawal :
    lost air (next air 0 []) [first] = true ∧
    lost water (next water 0 []) [flame] = false ∧
    lost water 0 [flame] = true ∧
    lost water (next water 0 []) [flame,b] = true := by decide

theorem lasts :
    let n := next water 0 []
    let m := next water n [flame]
    lost water m [flame] = false ∧
    lost water (next water m [flame]) [flame] = true ∧
    next water m [] = n := by decide

theorem inventory :
    tests matching = [true,true,false,true,false,true,false,true] ∧
    survives Reconstruction.regress 0 (Reconstruction.First Reconstruction.regress) :=
  ⟨revised,infinite.1⟩

def bearer (s : Inputs) :=
  ∀ w ∈ s.source :: s.extra, ∀ x ∈ s.remaining, x ∈ w

theorem medium (s : Inputs) (cut : Way) (x : Cause) (n : Nat)
    (h : bearer s) (hx : x ∈ s.remaining) (off : x ∈ cut) :
    lost s n cut = true ∧ next s n cut = 0 := by
  have fails : lost s n cut = true := by
    apply Classical.byContradiction
    intro q
    obtain ⟨w,hw,_,ok⟩ | ⟨_,ok⟩ := (scope ..).mp (Bool.eq_false_iff.mpr q)
    · exact ok x off (h _ hw x hx)
    · exact ok x off hx
  have offNow : presentNow s n cut = false := by simpa [lost] using fails
  have prodOff : produced s cut = false := by
    unfold presentNow at offNow; simp at offNow; exact offNow.1
  exact ⟨fails,by simp [next,prodOff,offNow]⟩

theorem measured :
    bearer air ∧ bearer water ∧
    ∀ n, (lost air n [a] = true ∧ next air n [a] = 0) ∧
      (lost water n [b] = true ∧ next water n [b] = 0) := by
  have l : bearer air := by simp [bearer,air]
  have h : bearer water := by simp [bearer,water]
  exact ⟨l,h,fun n => ⟨medium air [a] a n l (by simp [air]) (by simp),
    medium water [b] b n h (by simp [water]) (by simp)⟩⟩

-- The most recent cut is first. Here stable marks retention by an
-- undisturbed arrangement. The earlier countdown uses stable = false.
def history (s : Inputs) (stable : Bool) : List Way → Nat
  | [] => 0
  | cut :: past =>
    let n := history s stable past
    if stable then
      if produced s cut then s.capacity else if presentNow s n cut then n else 0
    else next s n cut

def after (s : Inputs) (stable : Bool) (past : List Way) (cut : Way) :=
  lost s (history s stable past) cut

theorem bounded (s : Inputs) (stable : Bool) (past : List Way) :
    history s stable past ≤ s.capacity := by
  induction past with
  | nil => exact Nat.zero_le _
  | cons cut past ih =>
    simp only [history,next]
    split <;> split <;> first | omega | split <;> omega

theorem provenance (s : Inputs) (stable : Bool) (past : List Way)
    (h : 0 < history s stable past) :
    ∃ since atTime earlier, past = since ++ atTime :: earlier ∧
      produced s atTime = true ∧
      ∀ t ∈ since, ∀ x ∈ t, x ∉ s.remaining := by
  induction past with
  | nil => exact False.elim (Nat.lt_irrefl 0 h)
  | cons cut past ih =>
    cases p : produced s cut
    · have left : 0 < history s stable past ∧ ∀ x ∈ cut, x ∉ s.remaining := by
        simp only [history,next,p,presentNow] at h
        cases stable <;> simp at h <;> grind
      obtain ⟨since,k,e,eq,hk,hs⟩ := ih left.1
      refine ⟨cut :: since,k,e,by simp [eq],hk,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact left.2
      · exact hs t ht
    · exact ⟨[],cut,past,rfl,p,by simp⟩

theorem no_creation (s : Inputs) (stable : Bool) (past : List Way)
    (none : ∀ t ∈ past, produced s t = false) (cut : Way) (off : produced s cut = false) :
    after s stable past cut = true := by
  have z : history s stable past = 0 := by
    by_cases h : 0 < history s stable past
    · obtain ⟨since,k,e,rfl,p,_⟩ := provenance _ _ _ h
      have := none k (by simp)
      exact Bool.noConfusion (this.symm.trans p)
    · omega
  simp [after,z,lost,presentNow,off]

theorem accessible :
    (∀ stable past, history air stable past = 0) ∧
    after air false [[]] [first] = true ∧ after water false [[]] [flame] = false :=
  ⟨fun s p => Nat.eq_zero_of_le_zero (bounded air s p),rfl,rfl⟩

def house : Inputs := {source := [worker,a,b],remaining := [a,b],capacity := 1}
theorem arrangement (n : Nat) :
    let historyOfHouse := List.replicate n [worker] ++ [[]]
    after house true historyOfHouse [worker] = false ∧
    after house true historyOfHouse [worker,a] = true ∧
    after house true (List.replicate n [worker]) [worker] = true := by
  have kept : history house true (List.replicate n [worker] ++ [[]]) = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,history,ih]
      rfl
  refine ⟨?_,?_,no_creation _ _ _ ?_ _ rfl⟩
  · unfold after; rw [kept]; rfl
  · unfold after; rw [kept]; rfl
  · intro t ht; obtain ⟨_,rfl⟩ := List.mem_replicate.mp ht; rfl

end Revision

end Philosophy.Arguments.SecondWay
end
