module

public import Philosophy.Arguments.Induction.Reconstruction

/-!
# Hume — Induction

What does vindication of a forecasting method establish about the immediate forecast?
-/

@[expose] public section
namespace Philosophy.Arguments.Induction

namespace Comparison

open Reconstruction.Bread

-- At k we have observed indices 0 ... k and predict loaf k+1.
def StableFrom (w : World) (k : Nat) := ∀ i, k ≤ i → w i = w k
def Settles (w : World) := ∃ k, StableFrom w k
structure Method where
  tip : World → Nat → Bool
  past : ∀ w v k, (∀ i, i ≤ k → w i = v i) → tip w k = tip v k

def last : Method := ⟨fun w k => w k,fun _ _ _ h => h _ (Nat.le_refl _)⟩
def exceptionAt (d : Nat) (m : Method) : Method :=
  ⟨fun w k => if k = d then !(m.tip w k) else m.tip w k, by
    intro w v k h
    rw [m.past w v k h]⟩
def fixed (b : Bool) : Method := ⟨fun _ _ => b,fun _ _ _ _ => rfl⟩

def right (m : Method) (w : World) (k : Nat) := m.tip w k = w (k+1)
def eventually (m : Method) (w : World) := ∃ d, ∀ k, d ≤ k → right m w k
def meets (m : Method) := ∀ w, Settles w → eventually m w
def neverMiss (m : Method) := ∀ w, Settles w → ∀ k, right m w k

theorem limit_last : meets last := by
  rintro w ⟨d,h⟩
  exact ⟨d,fun k hk => (h k hk).trans (h _ (by omega)).symm⟩

theorem finite_change (m r : Method) (d : Nat)
    (eq : ∀ w k, d ≤ k → m.tip w k = r.tip w k) :
    meets m ↔ meets r := by
  constructor
  · intro h w s
    obtain ⟨b,t⟩ := h w s
    exact ⟨max b d,fun k hk => (eq w k (by omega)).symm.trans (t k (by omega))⟩
  · intro h w s
    obtain ⟨b,t⟩ := h w s
    exact ⟨max b d,fun k hk => (eq w k (by omega)).trans (t k (by omega))⟩

theorem contrary (d : Nat) :
    meets (exceptionAt d last) ∧
    ∀ w, (exceptionAt d last).tip w d ≠ last.tip w d := by
  refine ⟨(finite_change _ last (d+1) ?_).mpr limit_last,?_⟩
  · intro w k h
    simp [exceptionAt,show k ≠ d by omega]
  · intro w
    simp [exceptionAt]

theorem constant_fails : ¬ meets (fixed true) := by
  intro h
  obtain ⟨d,q⟩ := h (fun _ => false) ⟨0,fun _ _ => rfl⟩
  have wrong : true = false := q d (Nat.le_refl _)
  contradiction

theorem tail (n : Nat) : Settles (changeAt n) := by
  refine ⟨n+2,?_⟩
  intro i hi
  simp [changeAt, Nat.not_lt.mpr hi]

theorem impossible (m : Method) : ¬ neverMiss m := by
  intro h
  have a := h steady ⟨0,fun _ _ => rfl⟩ 1
  have b := h (changeAt 0) (tail 0) 1
  have bad : true = false := a.symm.trans ((m.past steady (changeAt 0) 1
    (fun i hi => ((change 0).1 i (by omega)).symm)).trans b)
  contradiction

def sure (p : World → Prop) (n : Nat) :=
  ∀ w, E n w → p w → Forecast n w
def project (p : World → Prop) (n : Nat) :=
  (∀ w, E n w → p w → eventually last w) ∧
  (∀ w, E n w → p w → last.tip w (n+1) = true)

theorem grounded (n : Nat) : sure (fun w => w (n+2) = w (n+1)) n ∧
    ¬ sure (fun _ => True) n ∧
    ¬ sure (fun w => last.tip w (n+1) = true) n ∧
    ¬ sure Settles n := by
  obtain ⟨h,_,miss,_⟩ := change n
  exact ⟨fun _ e p => p.trans (e _ (by omega)),fun g => miss (g _ h trivial),
    fun g => miss (g _ h (h _ (by omega))),fun g => miss (g _ h (tail n))⟩

theorem strong (n : Nat) :
    ∃ w, E n w ∧ Forecast n w ∧ Settles w ∧ ¬ UP w := by
  obtain ⟨h,_,_,miss⟩ := change (n+1)
  exact ⟨_,fun i hi => h i (by omega),h _ (by omega),tail _,miss⟩

theorem proxy (n : Nat) : project Settles n :=
  ⟨fun w _ h => limit_last w h,fun _ he _ => he _ (by omega)⟩

def turn (n : Nat) : World :=
  fun i => if i < n+2 then true else decide (i % 2 = 0)
def clock : Method :=
  ⟨fun _ k => decide ((k+1)%2 = 0),fun _ _ _ _ => rfl⟩

theorem gazer (n : Nat) : E n (turn n) ∧
    eventually clock (turn n) ∧ ¬ eventually last (turn n) := by
  refine ⟨fun i h => by simp [turn,h],⟨n+2,?_⟩,?_⟩
  · intro i h
    simp [right,clock,turn,show ¬ i+1 < n+2 by omega]
  · rintro ⟨d,h⟩
    have q := h (d+n+2) (by omega)
    simp [right,last,turn,show ¬ d+n+2 < n+2 by omega,
      show ¬ d+n+2+1 < n+2 by omega] at q
    omega

def allow (p : World → Prop) (n : Nat) := sure p n ∨ project p n

theorem proxy_tests (n : Nat) :
    ¬ allow (fun _ => True) n ∧
    allow (fun w => w (n+2) = w (n+1)) n ∧
    ¬ allow (fun w => last.tip w (n+1) = true) n ∧ allow Settles n := by
  obtain ⟨he,_,miss⟩ := gazer n
  obtain ⟨g,b,h,_⟩ := grounded n
  exact ⟨fun a => a.elim b (fun p => miss (p.1 _ he trivial)),Or.inl g,
    fun a => a.elim h (fun p => miss (p.1 _ he (he _ (by omega)))),Or.inr (proxy n)⟩

def prompt (m : Method) := ∀ w k, StableFrom w k → right m w k

theorem rigid (m : Method) : prompt m ↔ ∀ w k, m.tip w k = w k := by
  constructor
  · intro h w k
    let v : World := fun i => w (min i k)
    have ok : StableFrom v k := fun i hi => by simp [v,Nat.min_eq_right hi]
    have agree : ∀ i, i ≤ k → w i = v i := fun i hi => by simp [v,Nat.min_eq_left hi]
    exact (m.past _ _ _ agree).trans ((h _ _ ok).trans (by simp [v]))
  · exact fun h w k s => (h w k).trans (s _ (by omega)).symm

theorem immediate (d : Nat) : prompt last ∧ ¬ prompt (exceptionAt d last) ∧
    ¬ prompt (fixed true) ∧ ∀ m, prompt m → meets m := by
  refine ⟨(rigid last).mpr (fun _ _ => rfl),fun h =>
    (contrary d).2 steady ((rigid _).mp h steady d),?_,?_⟩
  · intro h
    have bad : true = false := (rigid _).mp h (fun _ => false) 0
    contradiction
  · intro m h
    exact (finite_change m last 0 (fun w k _ => (rigid _).mp h w k)).mpr limit_last

def follower : Method where
  tip w k := if w (k-1) = w k then w k else !(w k)
  past w v k h := by
    rw [h (k-1) (by omega), h k (by omega)]

theorem one_later (w : World) (d : Nat) (h : StableFrom w d) :
    ∀ k, d < k → right follower w k := by
  intro k hk
  simp [right, follower,h (k-1) (by omega),h k (by omega),h (k+1) (by omega)]

theorem widened : meets follower ∧ (∀ n, eventually follower (turn n)) ∧
    ¬ ∃ m, prompt m ∧ (∀ n, eventually m (turn n)) := by
  refine ⟨?_,?_,?_⟩
  · rintro w ⟨d,h⟩
    exact ⟨d+1,one_later w d h⟩
  · intro n
    refine ⟨n+3,fun k hk => ?_⟩
    have a : ¬ ((k-1)%2=0 ↔ k%2=0) := by omega
    have b : (¬ k%2=0) ↔ (k+1)%2=0 := by omega
    simp [right, follower,turn,show ¬ k-1 < n+2 by omega,show ¬ k < n+2 by omega,
      show ¬ k+1 < n+2 by omega,a]
    by_cases e : k%2=0 <;> simp [← b,e]
  · rintro ⟨m,p,h⟩
    obtain ⟨d,t⟩ := h 0
    exact (gazer 0).2.2 ⟨d,fun k hk => ((rigid _).mp p _ _).symm.trans (t k hk)⟩

end Comparison

end Philosophy.Arguments.Induction
end
