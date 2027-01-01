module

public import Philosophy.Arguments.Halting.Reconstruction

/-!
# Turing — Undecidability and the halting problem

When can the test for ever printing zero supply a correct verdict on printing infinitely many
zeroes?
-/

@[expose] public section
namespace Philosophy.Arguments.Halting

namespace Comparison
open Reconstruction

abbrev Trace := Nat → Option Bool
def yes (s : Trace) (k : Nat) := s k = some true
def no (s : Trace) (k : Nat) := s k = some false
def serial (s : Trace) := ∃ k, no s k ∧ ∀ j, j < k → yes s j
def fair (s : Trace) := ∃ k, no s k
def more (n : Option Nat) (k : Nat) := ∀ m, n = some m → k < m
def reliable (n : Option Nat) (s : Trace) :=
  ∀ k, (yes s k → more n k) ∧ (no s k → ¬more n k)
def complete (s : Trace) := ∀ k, yes s k ∨ no s k

theorem sharp {n : Nat} {s : Trace} (r : reliable (some n) s) :
    serial s ↔ no s n ∧ ∀ j, j < n → yes s j := by
  constructor
  · rintro ⟨k,f,e⟩
    have l : n ≤ k := Nat.le_of_not_gt fun g => (r k).2 f (by simp [more,g])
    have u : k ≤ n := Nat.le_of_not_gt fun g => Nat.lt_irrefl n ((r n).1 (e n g) n rfl)
    rw [Nat.le_antisymm u l] at f e
    exact ⟨f,e⟩
  exact fun p => ⟨n,p⟩
-- Either of two workers can finish. The second skips the zero mask.
def fromIndex (s : Trace) (i : Nat) :=
  ∃ k, i ≤ k ∧ no s k ∧ ∀ j, i ≤ j → j < k → yes s j
def pair (s : Trace) := serial s ∨ fromIndex s 1
abbrev Plan := Trace → Prop
def transfers (p : Plan) (n : Option Nat) (s : Trace) (outer : Option Bool) :=
  ∃ b, outer = some b ∧ (b = true ↔ p s) ∧ (b = false ↔ n = none)
def runAll (n : Option Nat) (s : Trace) := reliable n s ∧ complete s
def gap (s : Trace) := reliable (some 2) s ∧ s 0 = none ∧ ∀ k, 0 < k → yes s k ∨ no s k
def absent (s : Trace) := yes s 0 ∧ yes s 1 ∧ ∀ k, 2 ≤ k → s k = none
def weaker (p : Plan) := (∀ s, serial s → p s) ∧ ∀ s, p s → fair s

theorem both : weaker serial ∧ weaker pair := by
  have k : ∀ s, serial s → fair s := by rintro _ ⟨i,h,_⟩; exact ⟨i,h⟩
  refine ⟨⟨fun _ => id,k⟩,fun _ => Or.inl,?_⟩
  rintro s (h|⟨i,_,h,_⟩)
  · exact k s h
  exact ⟨i,h⟩

theorem no_false {s : Trace} (r : reliable none s) : ¬fair s := by
  rintro ⟨k,h⟩
  exact (r k).2 h (by simp [more])

theorem exact_test {n : Option Nat} {s : Trace} {p : Plan} (w : weaker p)
    (r : runAll n s) : p s ↔ n ≠ none := by
  cases n with
  | none => exact iff_of_false (fun h => no_false r.1 (w.2 s h)) (fun k => k rfl)
  | some m =>
    refine iff_of_true (w.1 _ ((sharp r.1).mpr ⟨?_,?_⟩)) (by simp)
    · exact (r.2 m).resolve_left (fun k => Nat.lt_irrefl m ((r.1 m).1 k m rfl))
    exact fun i l => (r.2 i).resolve_right (fun f => (r.1 i).2 f (by simp [more,l]))

theorem rows {p : Plan} (w : weaker p) (s : Trace) :
    (no s 0 → p s) ∧ (runAll (some 2) s → p s) ∧
    (reliable none s → ¬p s) ∧
    (absent s → ¬p s ∧ ¬transfers p (some 2) s (some false)) ∧
    (∀ n b, runAll n s → ((b : Bool) = true ↔ p s) → transfers p n s (some b)) ∧
    (∀ n, ¬transfers p n s none) := by
  refine ⟨fun h => w.1 s ⟨0,h,by simp⟩,fun r => (exact_test w r).mpr (by simp),
    fun r h => no_false r (w.2 s h),?_,?_,by simp [transfers]⟩
  · rintro ⟨u,v,t⟩
    refine ⟨?_,by simp [transfers]⟩
    intro k
    obtain ⟨i,h⟩ := w.2 s k
    match i with
    | 0 => simp [no,show s 0 = some true from u] at h
    | 1 => simp [no,show s 1 = some true from v] at h
    | i+2 => simp [no,t (i+2) (by omega)] at h
  intro n b r e
  refine ⟨b,rfl,e,?_⟩
  rw [exact_test w r] at e
  cases b <;> simp_all

theorem missed {s : Trace} (g : gap s) :
    ¬serial s ∧ pair s ∧ (∀ b, ¬transfers serial (some 2) s b) ∧
    transfers pair (some 2) s (some true) := by
  have k : ¬serial s := fun h => by
    have e := ((sharp g.1).mp h).2 0 (by decide)
    simp [yes,g.2.1] at e
  have a : pair s := by
    refine .inr ⟨2,by decide,?_,?_⟩
    · exact (g.2.2 2 (by decide)).resolve_left (fun l => Nat.lt_irrefl _ ((g.1 2).1 l 2 rfl))
    exact fun i x l => (g.2.2 i x).resolve_right (fun f => (g.1 i).2 f (by simp [more,l]))
  exact ⟨k,a,by simp [transfers,k],by simp [transfers,a]⟩

-- A rejection takes d k steps to return, if it returns. Dovetail at stage t
-- by running each k ≤ t for t ticks from scratch.
def printed (d : Nat → Nat) (s : Trace) :=
  ∃ t k, k ≤ t ∧ d k ≤ t ∧ no s k
theorem schedule (d : Nat → Nat) (s : Trace) : printed d s ↔ fair s :=
  ⟨fun ⟨_,k,_,_,f⟩ => ⟨k,f⟩,fun ⟨k,f⟩ => ⟨k+d k,k,by omega,by omega,f⟩⟩

theorem revision :
    weaker fair ∧ (∀ s, gap s → fair s ∧ transfers fair (some 2) s (some true)) ∧
    (∀ n s, reliable n s → ((∃ b, transfers fair n s b) ↔
       (∀ m, n = some m → ∃ k, no s k))) := by
  refine ⟨⟨both.1.2,fun _ => id⟩,?_,?_⟩
  · intro s h
    have k := both.2.2 _ (missed h).2.1
    exact ⟨k,by simp [transfers,k]⟩
  intro n s r
  cases n with
  | none => simp [transfers,no_false r]
  | some m => simp [transfers,fair]

def honest (n : Option Nat) : Trace :=
  fun k => some (match n with | none => true | some m => decide (k < m))
def skipZero : Trace := fun k => if k = 0 then none else honest (some 2) k
def silence : Trace := fun k => if k < 2 then some true else none
def skipOne : Trace := fun k => if k = 1 then none else honest (some 2) k

theorem witnesses :
    (∀ n, runAll n (honest n)) ∧ no (honest (some 0)) 0 ∧ gap skipZero ∧
    absent silence ∧ reliable (some 2) silence ∧ reliable none silence ∧
    reliable (some 2) skipOne ∧ ¬pair skipOne ∧ fair skipOne := by
  have e : ∀ n, runAll n (honest n) := by
    intro n
    cases n <;> simp [runAll,reliable,complete,honest,more,yes,no] <;> omega
  refine ⟨e,rfl,⟨?_,rfl,?_⟩,⟨rfl,rfl,fun k t => ite_eq_right (by omega)⟩,?_,?_,?_,?_,⟨2,rfl⟩⟩
  · intro k
    by_cases z : k = 0
    · simp [yes,no,skipZero,z]
    simp only [yes,no,skipZero,ite_eq_right z]
    exact (e _).1 k
  · intro k h
    simp only [yes,no,skipZero,ite_eq_right (show k ≠ 0 by omega)]
    exact (e _).2 k
  · intro k
    by_cases h : k < 2 <;> simp [yes,no,silence,h,more]
  · intro k
    by_cases h : k < 2 <;> simp [yes,no,silence,h,more]
  · intro k
    by_cases z : k = 1
    · simp [yes,no,skipOne,z]
    simp only [yes,no,skipOne,ite_eq_right z]
    exact (e _).1 k
  · have l : ∀ k, no skipOne k → 1 < k := by
      intro k h
      by_cases z : k = 1 <;> simp [no,skipOne,z,honest] at h
      omega
    rintro (⟨k,h,t⟩|⟨k,_,h,t⟩)
    · have z := t 1 (l k h); simp [yes,skipOne] at z
    · have z := t 1 (by decide) (l k h); simp [yes,skipOne] at z
end Comparison

end Philosophy.Arguments.Halting
end
