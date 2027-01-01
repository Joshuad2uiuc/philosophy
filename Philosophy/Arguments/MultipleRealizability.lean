module

public import Philosophy.Arguments.MultipleRealizability.Readings
public import Philosophy.Arguments.MultipleRealizability.Comparison

/-!
# Putnam — Multiple realizability

Identify one group of powers whose joint presence coincides with the target in every admissible
continuation.
-/

@[expose] public section
namespace Philosophy.Arguments.MultipleRealizability

namespace Revision
open Comparison

open State Rule
abbrev Power := State → State → Prop
def passes (r : Rule) (u : Power) := ¬blocked r {power := u}

theorem before :
    ¬passes named one ∧ passes causal one ∧ ¬passes causal leak := by
  simp [passes,fine_cells,power_cases.2.2.2.1,power_cases.2.1]

-- The group of powers is selected once and held fixed across populations.
def uniform {T : Type} (p : T → Power) :=
  matchSet (fun x : T × State => pain x.2) (fun x => p x.1 x.2)

theorem returns (u : Power) :
    uniform (fun _ : Unit => u) ↔ passes causal u := by
  have k : uniform (fun _ : Unit => u) ↔ matchSet pain u := by
    constructor
    · rintro ⟨g,h,t⟩
      exact ⟨g,h,fun s => t ((),s)⟩
    rintro ⟨g,h,t⟩
    exact ⟨g,h,fun s => t s.2⟩
  simp [passes,fine_cells,k]

theorem necessary {T : Type} (p : T → Power) (u : uniform p) (i : T) :
    matchSet pain (p i) := by
  obtain ⟨g,h,k⟩ := u
  exact ⟨g,h,fun x => k (i,x)⟩

def calibrate (same : Bool) (t : Bool) := if same || !t then one else leak

theorem after (s : Bool) : uniform (calibrate s) ↔ s = true := by
  cases s
  · exact iff_of_false (fun k => power_cases.2.1 (necessary _ k true)) (by decide)
  exact iff_of_true ⟨fun _ => True,⟨A,trivial⟩,fun x => ⟨fun h _ _ => h,fun h => h A trivial⟩⟩ rfl

def sharedIndex {T : Type} (p : T → Power) (i : State) :=
  ∀ t x, pain x → p t x i

theorem exact_cut {T : Type} (p : T → Power) :
    uniform p ↔ (∃ i, sharedIndex p i) ∧
      ∀ t x, (∀ i, sharedIndex p i → p t x i) → pain x := by
  unfold uniform
  rw [Comparison.intersection]
  simp [share,sharedIndex]

def constrained (p : Power) := ∀ x i, p x i ↔ pain x

theorem robust {T : Type} (p : T → Power) (h : ∀ t, constrained (p t)) : uniform p :=
  ⟨fun _ => True,⟨A,trivial⟩,fun _ =>
    ⟨fun k i _ => (h _ _ i).mpr k,fun k => (h _ _ _).mp (k A trivial)⟩⟩

-- Independent contrasts. Locally either detector can pick out pain.
def swapped (t : Bool) (x i : State) :=
  pain x ∧ i = if t then A else B

theorem shift :
    (∀ t, passes causal (swapped t)) ∧ ¬uniform swapped := by
  constructor
  · intro t
    have e : matchSet pain (swapped t) := by
      let a := if t then A else B
      refine ⟨(· = a),⟨a,rfl⟩,fun x => ⟨?_,fun h => (h a rfl).1⟩⟩
      rintro h _ rfl
      exact ⟨h,rfl⟩
    simp [passes,fine_cells,e]
  intro u
  obtain ⟨i,k⟩ := ((exact_cut _).mp u).1
  have d : A = B := (k true A (.inl rfl)).2.symm.trans (k false A (.inl rfl)).2
  cases d

end Revision

end Philosophy.Arguments.MultipleRealizability
end
