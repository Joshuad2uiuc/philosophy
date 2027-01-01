module

public import Philosophy.Arguments.Halting.Readings
public import Philosophy.Arguments.Halting.Comparison

/-!
# Turing — Undecidability and the halting problem

Permit search attempts to run out of order while preserving the order of actual digit
production.
-/

@[expose] public section
namespace Philosophy.Arguments.Halting

namespace Revision

open Comparison

structure Searches where
  trace : Nat → Trace
  delay : Nat → Nat → Nat
  value : Nat → Nat → Bool

def issued (s : Searches) (i t : Nat) (d : Bool) :=
  ∃ k, k ≤ t ∧ s.delay i k ≤ t ∧ no (s.trace i) k ∧ s.value i k = d

def ordered (s : Searches) (n : Nat) (digits : Nat → Bool) :=
  ∃ t, ∀ i, i ≤ n → issued s i (t+i) (digits i)

def sound (s : Searches) (digits : Nat → Bool) :=
  ∀ i k, no (s.trace i) k → s.value i k = digits i

theorem ready (s : Searches) (n : Nat) (d : Nat → Bool) (h : sound s d) :
    ordered s n d ↔ ∀ i, i ≤ n → fair (s.trace i) := by
  constructor
  · rintro ⟨t,a⟩ i le
    obtain ⟨k,l,v,p,_⟩ := a i le
    exact (Comparison.schedule (s.delay i) _).mp ⟨t+i,k,l,v,p⟩
  · intro all
    suffices b : ∃ t, ∀ i, i ≤ n → issued s i t (d i) by
      obtain ⟨t,p⟩ := b
      refine ⟨t,?_⟩
      intro i le
      obtain ⟨k,l,v,u,f⟩ := p i le
      exact ⟨k,by omega,by omega,u,f⟩
    induction n with
    | zero =>
      obtain ⟨t,k,l,v,p⟩ := (Comparison.schedule (s.delay 0) _).mpr (all 0 (by omega))
      refine ⟨t,?_⟩
      intro i le
      obtain rfl : i = 0 := by omega
      exact ⟨k,l,v,p,h _ _ p⟩
    | succ n ih =>
      obtain ⟨t,a⟩ := ih (fun i _ => all i (by omega))
      obtain ⟨u,k,l,v,p⟩ := (Comparison.schedule (s.delay (n+1)) _).mpr (all (n+1) (by omega))
      refine ⟨t+u,?_⟩
      intro i le
      by_cases e : i = n+1
      · subst i
        exact ⟨k,by omega,by omega,p,h _ _ p⟩
      obtain ⟨j,b,c,w,q⟩ := a i (by omega)
      exact ⟨j,by omega,by omega,w,q⟩

def sample (hit : Bool) : Searches :=
  ⟨fun i k => if (i == 0 && k == 1 && hit) || (i == 1 && k == 0)
                then some false else none,
    fun i k => i + k + 3,fun i _ => i == 1⟩
def digits (i : Nat) := i == 1

theorem serial_test (b : Bool) : ¬ (∀ i, i ≤ 1 → serial ((sample b).trace i)) := by
  intro a
  obtain ⟨k,h,q⟩ := a 0 (by decide)
  cases k with
  | zero => contradiction
  | succ k =>
    have := q 0 (by omega)
    contradiction

theorem one (b : Bool) : fair ((sample b).trace 1) := ⟨0,rfl⟩

theorem test (b : Bool) : ordered (sample b) 1 digits ↔ b = true := by
  rw [ready _ _ _ (fun _ _ _ => rfl)]
  constructor
  · intro a
    obtain ⟨k,h⟩ := a 0 (by decide)
    cases b
    · simp [no,sample] at h
    · rfl
  · rintro rfl i h
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact ⟨1,rfl⟩
    · exact one _

theorem returned (s : Searches) (d : Nat → Bool) (h : sound s d) :
    (∀ n, ordered s n d) ↔ ∀ i, fair (s.trace i) :=
  ⟨fun all i => (ready s i d h).mp (all i) i (Nat.le_refl _),
   fun all n => (ready s n d h).mpr (fun i _ => all i)⟩

def slow : Searches := ⟨fun _ _ => some false,fun i _ => i+i, fun _ _ => false⟩

theorem unbounded :
    (∀ n, ordered slow n (fun _ => false)) ∧
    ¬ ∃ t, ∀ i, issued slow i (t+i) false := by
  refine ⟨(returned _ _ (fun _ _ _ => rfl)).mpr (fun _ => ⟨0,rfl⟩),?_⟩
  rintro ⟨t,h⟩
  obtain ⟨k,_,delay,_⟩ := h (t+1)
  simp only [slow] at delay
  omega

def conflict : Searches := ⟨fun _ _ => some false,fun _ _ => 1, fun _ k => k == 1⟩

theorem competing :
    (∀ n, ordered conflict n (fun _ => false) ∧ ordered conflict n (fun _ => true)) ∧
    ¬ ∃ d, sound conflict d := by
  constructor
  · intro n
    exact ⟨⟨1,fun i _ => ⟨0,by omega,by simp [conflict],rfl,rfl⟩⟩,
           ⟨1,fun i _ => ⟨1,by omega,by simp [conflict],rfl,rfl⟩⟩⟩
  · rintro ⟨d,h⟩
    have e : false = true := (h 0 0 rfl).trans (h 0 1 rfl).symm
    contradiction

theorem correct (s : Searches) (n : Nat) (d e : Nat → Bool)
    (h : sound s d) (p : ordered s n e) :
    ∀ i, i ≤ n → e i = d i := by
  obtain ⟨_,all⟩ := p
  intro i le
  obtain ⟨k,_,_,q,f⟩ := all i le
  exact f.symm.trans (h i k q)

theorem total_branch (s : Trace) (h : complete s) : serial s ↔ fair s := by
  refine ⟨Comparison.both.1.2 s,?_⟩
  rintro ⟨i,n⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases t : serial s
    · exact t
    exact ⟨i,n,fun j l => (h j).resolve_right (fun m => t (ih j l m))⟩

end Revision

end Philosophy.Arguments.Halting
end
