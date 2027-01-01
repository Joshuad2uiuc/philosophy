module

public import Philosophy.Arguments.IsOught.Readings
public import Philosophy.Arguments.IsOught.Comparison

/-!
# Hume — The is–ought gap

Keep the agency requirement. Select the standard using the rescuer’s information, applying the
fully informed ranking only once the location is given.
-/

@[expose] public section
namespace Philosophy.Arguments.IsOught

namespace Revision
open Comparison

open Comparison.Reading Reconstruction.DML
inductive Act | stopA | stopB | leave deriving DecidableEq
open Act

def lives (occupiedA : Bool) : Act → Nat
  | stopA => if occupiedA then 10 else 0
  | stopB => if occupiedA then 0 else 10
  | leave => 9

def top (v : Act → Nat) : Standard Act := by
  refine ⟨fun a => ∀ b, v b ≤ v a,?_⟩
  by_cases h : v stopA ≤ v stopB
  · by_cases k : v stopB ≤ v leave
    · exact ⟨leave,by intro b; cases b <;> omega⟩
    exact ⟨stopB,by intro b; cases b <;> omega⟩
  by_cases k : v stopA ≤ v leave
  · exact ⟨leave,by intro b; cases b <;> omega⟩
  exact ⟨stopA,by intro b; cases b <;> omega⟩

def advice (r : Reading) (v : Act → Nat) (a : Act) :=
  duty r (top v) id (fun b => b = a)

theorem choosing (r : Reading) (v : Act → Nat) (a : Act) :
    advice r v a ↔ ∀ b, b ≠ a → v b < v a := by
  constructor
  · intro d
    have unique : ∀ b, (top v).S b → b = a :=
      fun b k => realizes r id _ b (d b k)
    obtain ⟨u,h⟩ := (top v).inhabited
    have e := unique u h
    subst u
    intro b ne
    apply Nat.lt_of_not_ge
    exact fun g => ne (unique b fun x => Nat.le_trans (h x) g)
  intro t b k
  have e : b = a := Classical.byContradiction fun ne => Nat.not_le_of_lt (t b ne) (k a)
  have g : secures id (fun u => u = a) b := fun x m => Eq.trans m e
  have alt : ∃ x, x ≠ a := by
    cases a
    · exact ⟨stopB,by decide⟩
    · exact ⟨leave,by decide⟩
    exact ⟨stopA,by decide⟩
  cases r
  · exact e
  · exact g
  exact ⟨g,alt⟩

theorem objective (r : Reading) :
    (¬ ∀ a, advice r (lives a) leave) ∧ advice r (lives true) stopA ∧
    advice r (lives false) stopB := by
  refine ⟨fun d => (by decide : ¬ 10 < 9)
    ((choosing _ _ _).mp (d true) stopA (by decide)),?_,?_⟩ <;>
    apply (choosing _ _ _).mpr <;> intro a <;> cases a <;> simp [lives]

theorem inherited :
    (¬ ∀ a, advice guarantee (lives a) leave) ∧ advice guarantee (lives true) stopA ∧
    (¬ ∀ a, advice deliberative (lives a) leave) ∧ advice deliberative (lives true) stopA :=
  ⟨(objective _).1,(objective _).2.1,(objective _).1,(objective _).2.1⟩

def expected (x y : Nat) (a : Act) := x * lives true a + y * lives false a
def floor (a : Act) := min (lives true a) (lives false a)

theorem cutoff (r : Reading) (x y : Nat) :
    (advice r (expected x y) leave ↔ x < 9*y ∧ y < 9*x) ∧
    (advice r (expected x y) stopA ↔ 9*y < x) ∧
    (advice r (expected x y) stopB ↔ 9*x < y) := by
  simp only [choosing]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    have a := h stopA (by decide)
    have b := h stopB (by decide)
    simp [expected,lives] at a b
    omega
  · intro h a
    cases a <;> simp [expected,lives] <;> omega
  · intro h
    have t := h leave (by decide)
    simp [expected,lives] at t
    omega
  · intro h a
    cases a <;> simp [expected,lives] <;> omega
  · intro h
    have t := h leave (by decide)
    simp [expected,lives] at t
    omega
  intro h a
  cases a <;> simp [expected,lives] <;> omega

theorem revised (r : Reading) :
    advice r (expected 1 1) leave ∧ ¬ advice r (expected 1 1) stopA ∧
    advice r (expected 1 0) stopA ∧ advice r (expected 0 1) stopB :=
  ⟨(cutoff _ _ _).1.mpr (by decide),fun h => (by decide : ¬9*1 < 1)
    ((cutoff _ _ _).2.1.mp h),(cutoff _ _ _).2.1.mpr (by decide),
    (cutoff _ _ _).2.2.mpr (by decide)⟩

theorem worst (r : Reading) :
    advice r floor leave ∧ ¬ advice r floor stopA := by
  rw [choosing,choosing]
  exact ⟨by intro a; cases a <;> simp [floor,lives],
    fun t => (by decide : ¬ 9 < 0) (t leave (by decide))⟩

theorem diverge (r : Reading) :
    advice r (expected 10 1) stopA ∧ ¬ advice r floor stopA ∧
    (∀ a, ¬ advice r (expected 9 1) a) := by
  refine ⟨(cutoff _ _ _).2.1.mpr (by decide),(worst _).2,?_⟩
  intro a
  cases a <;> simp [(cutoff r 9 1).1,(cutoff r 9 1).2.1,(cutoff r 9 1).2.2]

theorem learn (r : Reading) (a : Act) :
    (advice r (expected 1 0) a ↔ advice r (lives true) a) ∧
    (advice r (expected 0 1) a ↔ advice r (lives false) a) := by
  have p : expected 1 0 = lives true := by funext b; simp [expected]
  have q : expected 0 1 = lives false := by funext b; simp [expected]
  rw [p,q]
  exact ⟨Iff.rfl,Iff.rfl⟩

variable {W C : Type}
noncomputable def rank (s : Standard W) (w : W) : Nat := by
  classical
  exact if s.S w then 1 else 0

def weighted (s t : Standard W) (x y : Nat) (w : W) : Prop :=
  ∀ v, x * rank s v + y * rank t v ≤ x * rank s w + y * rank t w

theorem singleton (s t : Standard W) (w : W) :
    weighted s t 1 0 w ↔ s.S w := by
  classical
  obtain ⟨u,h⟩ := s.inhabited
  constructor
  · intro k
    have z := k u
    apply Classical.byContradiction
    intro e
    simp [rank,h,e] at z
  intro g v
  by_cases b : s.S v <;> simp [rank,g,b]

theorem original (s t : Standard W) (u : Standard W)
    (hu : ∀ w, u.S w ↔ weighted s t 1 0 w) (r : Reading) (c : W → C) (q : W → Prop) :
    (duty r u c q ↔ duty r s c q) ∧ (refrain r u c q ↔ refrain r s c q) := by
  have e : ∀ w, u.S w ↔ s.S w := fun w => (hu w).trans (singleton s t w)
  simp only [duty,Ability.Ought,refrain,e]
  exact ⟨trivial,trivial⟩

def combined : Standard Act :=
  ⟨fun a => (top (lives true)).S a ∨ (top (lives false)).S a,
    stopA,.inl (by intro b; cases b <;> decide)⟩

theorem union_fails (r : Reading) :
    (∀ a, combined.S a ↔ a = stopA ∨ a = stopB) ∧
    ¬ duty r combined id (fun b => b = leave) ∧
    (∀ a, (top (expected 9 1)).S a ↔ a = stopA ∨ a = leave) := by
  refine ⟨?_,fun h => (by decide : stopA ≠ leave)
    (realizes r id _ stopA (h _ (.inl (by intro b; cases b <;> decide)))),?_⟩
  · intro a
    cases a
    · exact iff_of_true (.inl (by intro b; cases b <;> decide)) (.inl rfl)
    · exact iff_of_true (.inr (by intro b; cases b <;> decide)) (.inr rfl)
    refine iff_of_false ?_ (by decide)
    rintro (h|h)
    · exact (by decide : ¬ 10 ≤ 9) (h stopA)
    exact (by decide : ¬ 10 ≤ 9) (h stopB)
  intro a
  cases a
  · exact iff_of_true (by intro b; cases b <;> decide) (.inl rfl)
  · exact iff_of_false (fun h => (by decide : ¬ 90 ≤ 10) (h stopA)) (by decide)
  exact iff_of_true (by intro b; cases b <;> decide) (.inr rfl)
end Revision

end Philosophy.Arguments.IsOught
end
