module

public import Philosophy.Arguments.Retention.Reconstruction

/-!
# Husserl — Retention and the melody

What does the recurrence of a note in two successive short experiences permit one to infer
about hearing it again?
-/

@[expose] public section
namespace Philosophy.Arguments.Retention

namespace Comparison

open Reconstruction

-- Each act has an object and a presentation phase.
structure Act where
  origin : Nat
  phase : Nat

def showAt (shared : Bool) (t age : Nat) : Act :=
  ⟨t-age, if shared then t-age else t⟩
def fresh (pulse : Bool) (a : Act) := pulse = true ∨ a.phase = a.origin
def double (pulse : Bool) (a b : Act) :=
  fresh pulse a ∧ fresh pulse b ∧ a ≠ b
def pitch (s : Nat → Nat) (a : Act) := s a.origin

theorem object (s : Nat → Nat) (t i k : Nat) (h : i ≤ t) (m : Bool) :
    (showAt m (t+k) (i+k)).origin = (showAt m t i).origin ∧
    pitch s (showAt m (t+k) (i+k)) = retained s t i ∧
    (showAt m (t+k) (i+k) = showAt m t i ↔ m = true ∨ k = 0) := by
  rw [span_agreement s t i h]
  cases m <;> simp [pitch,showAt,spanRead,show t+k-(i+k) = t-i by omega]

theorem counting (m p : Bool) (i : Nat) :
    let a := showAt m (i+1) 0
    let b := showAt m (i+2) 1
    a.origin = b.origin ∧ fresh p a ∧
    (a = b ↔ m = true) ∧
    (double p a b ↔ p = true ∧ m = false) := by
  cases m <;> cases p <;> simp [fresh,showAt,double]

theorem echo (m p : Bool) (s : Nat → Nat) (i : Nat) (h : s i = s (i+1)) :
    let a := showAt m i 0
    let b := showAt m (i+1) 0
    pitch s a = pitch s b ∧ double p a b := by
  cases m <;> simp [pitch,showAt,double,fresh,h]

theorem separation (m : Bool) :
    ∃ s : Nat → Nat, ∃ i j, i < j ∧
    pitch s (showAt m i 0) = pitch s (showAt m j 1) ∧
    (showAt m i 0).origin ≠ (showAt m j 1).origin := by
  exact ⟨fun _ => 3,1,3,by decide,rfl,by simp [showAt]⟩

structure Chain where
  first : Nat
  mid : Nat
  terminal : Nat
  different : first ≠ terminal
  last_pair : mid ≠ terminal
  earlier : first ≠ mid

def together (c : Chain) (x y : Nat) :=
  (x = c.first ∧ y = c.mid) ∨ (x = c.mid ∧ y = c.first) ∨
  (x = c.mid ∧ y = c.terminal) ∨ (x = c.terminal ∧ y = c.mid)

def rise (s : Nat → Nat) (c : Chain) := s c.mid < s c.terminal

theorem chain (c : Chain) :
    together c c.first c.mid ∧ together c c.mid c.terminal ∧
    ¬ together c c.first c.terminal := by
  simp [together,c.earlier,c.different,c.last_pair.symm]

def reverse (c : Chain) : Chain :=
  ⟨c.terminal,c.mid,c.first,c.different.symm,c.earlier.symm,c.last_pair.symm⟩

theorem direction :
    ∃ c d, (∀ x y, together c x y ↔ together d x y) ∧
    rise id c ∧ ¬ rise id d := by
  let c : Chain := ⟨0,1,2,by decide,by decide,by decide⟩
  refine ⟨c,reverse c,?_,by unfold rise; decide +revert,by unfold rise; decide +revert⟩
  intro x y
  simp only [together,reverse]
  grind

theorem endpoint (c d : Chain) (s : Nat → Nat)
    (eq : ∀ x y, together c x y ↔ together d x y) (endAt : c.terminal = d.terminal) :
    c.mid = d.mid ∧ (rise s c ↔ rise s d) := by
  have h := (eq _ _).mp (chain c).2.1
  rw [endAt] at h
  have m : c.mid = d.mid := by
    simp [together,d.last_pair.symm,d.different.symm] at h
    exact h
  exact ⟨m,by rw [rise,rise,m,endAt]⟩

def neverAgain (new : Act → Prop) :=
  ∀ i j k, new (showAt false (i+j) j) → new (showAt false (i+k) k) → j = k

theorem boundary (new : Act → Prop) (first : ∀ i, new (showAt false i 0)) :
    neverAgain new ↔ ∀ i k, new (showAt false (i+k) k) ↔ k = 0 := by
  constructor
  · intro h i k
    exact ⟨fun a => h i k 0 a (first i),fun q => q.symm ▸ first i⟩
  · exact fun h i j k a b => ((h _ _).mp a).trans ((h _ _).mp b).symm

theorem center (c d : Chain) (eq : ∀ x y, together c x y ↔ together d x y) :
    c.mid = d.mid := by
  have h := (eq _ _).mp (chain c).1
  have g := (eq _ _).mp (chain c).2.1
  have n := c.different
  unfold together at h g
  grind

theorem terminal_pitch (c d : Chain) (s : Nat → Nat)
    (eq : ∀ x y, together c x y ↔ together d x y) (endAt : s c.terminal = s d.terminal) :
    rise s c ↔ rise s d := by rw [rise,rise,center _ _ eq,endAt]

theorem returns :
    ∃ c d s, (∀ x y, together c x y ↔ together d x y) ∧
      c.terminal ≠ d.terminal ∧ s c.terminal = s d.terminal ∧ rise s c ∧ rise s d := by
  let c : Chain := ⟨0,1,2,by decide,by decide,by decide⟩
  refine ⟨c,reverse c,fun i => if i = 1 then 0 else 2,?_,c.different.symm,rfl,
    by unfold rise; decide +revert,by unfold rise; decide +revert⟩
  intro x y
  simp only [together,reverse]
  grind

end Comparison

end Philosophy.Arguments.Retention
end
