module

public import Philosophy.Arguments.Sorites.Reconstruction

/-!
# The sorites — Where does the heap end?

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Sorites

/-!
## Alternative premises

Does disagreement about a heap’s boundary suffice to make a correct judgment unsafe?
-/

namespace Alternatives
open Reconstruction
variable {K : Type}

-- A fixed judgment about the same visible counts i and i+1.
def safeCut (p : K → Nat → Prop) (near : K → Prop) (i : Nat) :=
  ∀ k, near k → Change (p k) i

theorem agreement (p : K → Nat → Prop) (near : K → Prop) (a : K) (i : Nat)
    (up : ∀ k, Growing (p k)) (cut : Change (p a) i) :
    safeCut p near i ↔ ∀ k, near k → ∀ j, p a j ↔ p k j := by
  constructor
  · intro safe k hk j
    exact (reconstruct _ (up a) i cut j).trans (reconstruct _ (up k) i (safe k hk) j).symm
  · intro eq k hk
    exact ⟨fun h => cut.1 ((eq k hk i).mpr h), (eq k hk (i+1)).mp cut.2⟩

-- The largest nonheap count is k. Usage may shift either way.
def pile (k j : Nat) := k < j
def nearOne (a k : Nat) := k ≤ a+1 ∧ a ≤ k+1
def safeAnswer (a j : Nat) := ∀ k, nearOne a k → (pile a j ↔ pile k j)

theorem one_grain (a : Nat) : Change (pile a) a ∧ ¬ safeCut pile (nearOne a) a := by
  refine ⟨⟨Nat.lt_irrefl _, Nat.lt_succ_self _⟩, ?_⟩
  exact fun h => Nat.lt_irrefl _ (h (a+1) ⟨Nat.le_refl _, by omega⟩).2

theorem margin (a j : Nat) (pos : 0 < a) :
    safeAnswer a j ↔ j < a ∨ a+1 < j := by
  unfold safeAnswer nearOne pile
  constructor
  · intro safe
    have left := safe (a-1) (by omega)
    have right := safe (a+1) (by omega)
    omega
  · intro far k hk
    omega

-- Three practices. A neighboring speaker shares the cutoff, a remote
-- speaker does not. Keep both nearby speakers under consideration.
def speakers (k : Nat) := pile (if k ≤ 1 then 9 else 14)

theorem distant : Varies speakers ∧ safeCut speakers (fun k => k ≤ 1) 9 ∧
    ¬ Uniform speakers 9 ∧ (∀ k, Ends (speakers k) 20) ∧ (∀ k, Growing (speakers k)) := by
  refine ⟨⟨0,2,10,by simp [speakers,pile],by simp [speakers,pile]⟩, ?_, fun h => (by
    have bad := (h 2).2
    simp [speakers,pile] at bad), ?_, ?_⟩
  · intro k hk
    simp [speakers,hk,Change,pile]
  · intro k
    unfold Ends speakers pile
    split <;> omega
  · intro k i j le h
    exact Nat.lt_of_lt_of_le h le

end Alternatives

/-!
## Boundary case

Does the grain after the first silence force a verdict?
-/

namespace Boundary
open Reconstruction
variable {K : Type} (p : K → Nat → Prop) (deny : Nat → Prop)

def Sound : Prop := ∀ i, deny i → DefSmall p i
def Complete : Prop := ∀ i, DefSmall p i → deny i
def Last (i : Nat) : Prop := deny i ∧ ¬ deny (i+1)

theorem next_grain (up : ∀ k, Growing (p k)) (diff : Varies p)
    (safe : Sound p deny) (i : Nat) (stop : Last deny i) :
    ¬ DefHeap p (i+1) ∧
    (Borderline p (i+1) ↔ (DefSmall p (i+1) → deny (i+1))) := by
  have h := modest_tolerance p up diff i (safe i stop.1)
  exact ⟨h, fun b s => (b.2 s).elim, fun c => ⟨h, fun s => stop.2 (c s)⟩⟩

theorem maximal (up : ∀ k, Growing (p k)) (diff : Varies p)
    (safe : Sound p deny) (full : Complete p deny) (i : Nat) (stop : Last deny i) :
    Borderline p (i+1) ∧ ¬ Uniform p i := by
  have h := ((next_grain p deny up diff safe i stop).2).mpr (full _)
  exact ⟨h, fun same => h.1 fun k => (same k).2⟩

def pair (n : Nat) (k : Bool) (i : Nat) : Prop := (if k then n else 9) ≤ i

theorem pair_setup (n : Nat) (hn : 9 < n) (hi : n ≤ 11) :
    (∀ k, Ends (pair n k) 11) ∧ (∀ k, Growing (pair n k)) ∧ Varies (pair n) := by
  refine ⟨fun k => ?_, fun _ _ _ le h => Nat.le_trans h le, ⟨false, true, 9, ?_, ?_⟩⟩
  · cases k <;> simp [Ends, pair] <;> omega
  · exact Nat.le_refl _
  · exact Nat.not_le.mpr hn

theorem early :
    Sound (pair 10) (fun i => i ≤ 6) ∧ Last (fun i => i ≤ 6) 6 ∧
    DefSmall (pair 10) 7 ∧ DefSmall (pair 10) 8 ∧ ¬ Borderline (pair 10) 7 := by
  have s : DefSmall (pair 10) 8 := by intro k; cases k <;> unfold pair <;> decide
  have t : DefSmall (pair 10) 7 := fun k h => s k (Nat.le_trans h (by decide))
  exact ⟨fun _ le k h => t k (Nat.le_trans h (Nat.le_trans le (by decide))),
    ⟨by decide, by decide⟩, t, s, fun h => h.2 t⟩

theorem after_silence (up : ∀ k, Growing (p k)) (diff : Varies p)
    (safe : Sound p deny) (full : Complete p deny) (i : Nat) (stop : Last deny i)
    (yes : Nat → Prop) (positive : ∀ j, yes j → DefHeap p j) :
    ¬ yes (i+1) ∧ ¬ DefSmall p (i+2) ∧ (Borderline p (i+2) ↔ ¬ DefHeap p (i+2)) := by
  have h := (maximal p deny up diff safe full i stop).1
  have t : ¬ DefSmall p (i+2) :=
    fun s => h.2 fun k x => s k (up k _ _ (Nat.le_succ _) x)
  exact ⟨fun y => h.1 (positive _ y), t, fun b => b.1, fun b => ⟨b, t⟩⟩

theorem common_stop (n : Nat) (hn : 9 < n) (hi : n ≤ 11) :
    Sound (pair n) (fun i => i ≤ 8) ∧ Complete (pair n) (fun i => i ≤ 8) ∧
    Last (fun i => i ≤ 8) 8 ∧ Borderline (pair n) 9 ∧
    ¬ (∃ i, i < 11 ∧ Uniform (pair n) i) := by
  obtain ⟨ends, up, diff⟩ := pair_setup n hn hi
  have safe : Sound (pair n) (fun i => i ≤ 8) := by
    intro i le k
    cases k <;> simp [pair] <;> omega
  have full : Complete (pair n) (fun i => i ≤ 8) :=
    fun i h => Nat.le_of_lt_succ (Nat.lt_of_not_ge (h false : ¬ 9 ≤ i))
  have stop : Last (fun i => i ≤ 8) 8 := ⟨by decide, by decide⟩
  exact ⟨safe, full, stop, (maximal _ _ up diff safe full 8 stop).1,
    fun c => (unanimous_iff _ 11 false ends up).mp c diff⟩

theorem different_replies :
    DefHeap (pair 10) 10 ∧ Borderline (pair 11) 10 ∧
    Change (pair 10 true) 9 ∧ ¬ Change (pair 10 false) 9 := by
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, ⟨?_, ?_⟩, fun h => h.1 (Nat.le_refl _)⟩
  · intro k; cases k <;> unfold pair <;> decide
  · exact Nat.not_succ_le_self _ (h true)
  · exact h false (Nat.le_succ _)
  · exact Nat.not_succ_le_self _
  · exact Nat.le_refl _

def alarm (n : Nat) : Bool := decide (n = 11)
def tracks (i : Nat) (answer : Bool → Bool) : Prop :=
  ∀ n, 9 ≤ n → n ≤ 11 → (answer (alarm n) = true ↔ n ≤ i)

theorem cue_return :
    tracks 10 Bool.not ∧ ¬ ∃ answer, tracks 9 answer := by
  constructor
  · intro n lo hi
    simp [alarm]
    omega
  · rintro ⟨a, h⟩
    have y := (h 9 (by decide) (by decide)).mpr (by decide)
    exact Nat.not_succ_le_self _ ((h 10 (by decide) (by decide)).mp y)
end Boundary

/-!
## Related arguments

Can Chrysippus tell when to stop, if a judgment must also be known safe before he gives it?
-/

namespace Exchange

open Reconstruction

abbrev Practice (N : Nat) := Fin (N+1)
def heap {N : Nat} (a : Practice N) (i : Nat) := 1+a.val < i
def near {N : Nat} (a b : Practice N) :=
  a.val ≤ b.val+1 ∧ b.val ≤ a.val+1

def test {N : Nat} (r : Practice N → Practice N → Prop)
    (p : Practice N → Prop) : Nat → Practice N → Prop
  | 0 => p
  | d+1 => fun a => ∀ b, r a b → test r p d b

variable {N : Nat}
def no (d : Nat) (a : Practice N) (i : Nat) := test near (fun b => ¬heap b i) d a
def yes (d : Nat) (a : Practice N) (i : Nat) := test near (fun b => heap b i) d a
def breaksAt (f : Nat → Prop) (i : Nat) := f i ∧ ¬f (i+1)

theorem endpoints (a : Practice N) : Ends (heap a) (N+2) ∧ Growing (heap a) :=
  ⟨⟨by unfold heap; omega,by unfold heap; omega⟩,fun _ _ h p => Nat.lt_of_lt_of_le p h⟩

theorem original (a : Practice N) (v : 0 < N) :
    ∃ i, i < N+2 ∧ Change (heap a) i ∧ ¬Uniform (@heap N) i ∧
      ∀ j, Change (heap a) j → j = i := by
  apply hidden_cut (@heap N) (N+2) (fun b => (endpoints b).1)
    (fun b => (endpoints b).2) _ a
  exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,2,by unfold heap; simp,by unfold heap; simp⟩

theorem depth (d : Nat) (a : Practice N) (i : Nat) :
    no d a i ↔ i ≤ 1 + (a.val-d) := by
  induction d generalizing a with
  | zero => simp [no,test,heap]
  | succ d ih =>
    constructor
    · intro h
      let b : Practice N := ⟨a.val-1,by omega⟩
      have e := (ih b).mp (h b (by unfold near; simp only [b]; omega))
      simp only [b] at e
      omega
    · intro h b m
      apply (ih b).mpr
      unfold near at m
      omega

theorem affirmative (d : Nat) (a : Practice N) (i : Nat) :
    yes d a i ↔ 1 + min (a.val+d) N < i := by
  induction d generalizing a with
  | zero => simp [yes,test,heap,Nat.min_eq_left (show a.val ≤ N by omega)]
  | succ d ih =>
    constructor
    · intro h
      let b : Practice N := ⟨min (a.val+1) N,by omega⟩
      have e := (ih b).mp (h b (by unfold near; simp only [b]; omega))
      simp only [b] at e
      omega
    · intro h b m
      apply (ih b).mpr
      unfold near at m
      omega

theorem saturation (d : Nat) (a : Practice N) (i : Nat) (long : N ≤ d) :
    (no d a i ↔ DefSmall (@heap N) i) ∧ (yes d a i ↔ DefHeap (@heap N) i) := by
  rw [depth,affirmative]
  unfold DefSmall DefHeap Definite heap
  constructor
  · exact ⟨fun _ _ => by omega,fun h => by have := h ⟨0,by omega⟩; simp only at this; omega⟩
  · exact ⟨fun _ _ => by omega,fun h => by have := h ⟨N,by omega⟩; simp only at this; omega⟩

def Margin (n : Nat) (C K : Nat → Prop) := ∀ i, i < n → K i → C (i+1)

theorem cold_step {n : Nat} {C A K : Nat → Prop} (start : C 0) (last : ¬C n)
    (attends : ∀ i, i < n → A i → K i) (m : Margin n C K) :
    ∃ i, i < n ∧ C i ∧ ¬C (i+1) ∧ ¬A i := by
  obtain ⟨i,hi,k,u⟩ := some_change (fun i => ¬C i) n ⟨fun f => f start,last⟩
  exact ⟨i,hi,Classical.byContradiction k,u,fun p => u (m i hi (attends i hi p))⟩

theorem translation (d : Nat) (a : Practice N) :
    Margin (N+2) (no d a) (no (d+1) a) ↔ d < a.val := by
  unfold Margin
  simp only [depth]
  constructor
  · intro h
    have t := h 1 (by omega) (by omega)
    omega
  · intros
    omega

theorem loss (d : Nat) (a : Practice N) (room : d < a.val)
    (A : Nat → Prop) (attend : ∀ i, i < N+2 → A i → no (d+1) a i) :
    ∃ i, i < N+2 ∧ no d a i ∧ ¬no d a (i+1) ∧ ¬A i :=
  cold_step ((depth _ _ _).mpr (by omega))
    (fun h => by have := (depth _ _ _).mp h; omega) attend ((translation _ _).mpr room)

theorem stop (d : Nat) (a : Practice N) (i : Nat) :
    breaksAt (no d a) i ↔ i = 1 + (a.val-d) := by
  simp only [breaksAt,depth]
  omega

theorem silent (d : Nat) (a : Practice N) (i : Nat) (varies : N > 0)
    (last : breaksAt (no (d+1) a) i) :
    ¬no (d+1) a (i+1) ∧ ¬yes (d+1) a (i+1) := by
  have e := (stop _ _ _).mp last
  rw [depth,affirmative]
  omega

theorem next_grain (d : Nat) (a : Practice N) (i : Nat)
    (last : breaksAt (no (d+1) a) i) :
    yes (d+1) a (i+2) ↔ min (a.val+d+1) N ≤ a.val-(d+1)+1 := by
  have e := (stop _ _ _).mp last
  rw [affirmative]
  omega

def up {N : Nat} (a b : Practice N) := near a b ∧ a.val ≤ b.val

theorem upward (d : Nat) (a : Practice N) (i : Nat) :
    test up (fun b => ¬heap b i) d a ↔ ¬heap a i := by
  induction d generalizing a with
  | zero => exact Iff.rfl
  | succ d ih =>
    constructor
    · intro h
      exact (ih a).mp (h a (by unfold up near; omega))
    · intro h b t
      apply (ih b).mpr
      have := t.2
      unfold heap at *
      omega

theorem split_replies :
    breaksAt (no 1 (⟨0,by decide⟩ : Practice 2)) 1 ∧
    breaksAt (no 2 (⟨1,by decide⟩ : Practice 2)) 1 ∧
    yes 1 (⟨0,by decide⟩ : Practice 2) 3 ∧
    ¬yes 2 (⟨1,by decide⟩ : Practice 2) 3 := by
  simp only [stop,affirmative]
  decide

theorem recognized (d : Nat) (a : Practice N) (i : Nat)
    (last : breaksAt (no d a) i) :
    test near (fun b => breaksAt (no d b) i) 1 a ↔
      a.val < d ∨ (a.val = d ∧ a.val = N) := by
  have e := (stop _ _ _).mp last
  constructor
  · intro h
    let l : Practice N := ⟨a.val-1,by omega⟩
    let u : Practice N := ⟨min (a.val+1) N,by omega⟩
    have p := (stop _ _ _).mp (h l (by simp only [near,l]; omega))
    have q := (stop _ _ _).mp (h u (by simp only [near,u]; omega))
    simp only [u,l] at p q
    omega
  · intro h b k
    apply (stop _ _ _).mpr
    unfold near at k
    omega

theorem caution :
    let a : Practice 4 := ⟨4,by decide⟩
    let speak := fun i : Nat => i ≤ 1
    (∀ i, speak i → no 1 a i) ∧ breaksAt speak 1 ∧ no 1 a 2 ∧ no 1 a 3 := by
  intro a speak
  simp only [depth,breaksAt,a,speak]
  exact ⟨by omega, by decide⟩

theorem same_depth :
    let a : Practice 2 := ⟨0,by decide⟩
    let b : Practice 2 := ⟨1,by decide⟩
    breaksAt (no 1 a) 1 ∧ breaksAt (no 1 b) 1 ∧ yes 1 a 3 ∧ ¬yes 1 b 3 ∧
    test near (fun z => breaksAt (no 1 z) 1) 1 a ∧
    ¬test near (fun z => breaksAt (no 1 z) 1) 1 b := by
  intro a b
  have sa : breaksAt (no 1 a) 1 := (stop _ _ _).mpr (by decide)
  have sb : breaksAt (no 1 b) 1 := (stop _ _ _).mpr (by decide)
  refine ⟨sa,sb,?_,?_,(recognized _ _ _ sa).mpr ?_,mt (recognized _ _ _ sb).mp ?_⟩
  all_goals simp [affirmative,a,b]

end Exchange

end Philosophy.Arguments.Sorites
end
