module

public import Std

/-!
# The sorites — Where does the heap end?

When no one can say which grain makes a heap, is the boundary unsettled or simply unknown?
-/

@[expose] public section
namespace Philosophy.Arguments.Sorites

namespace Reconstruction

/-- Counts run from 0 to the heap endpoint n, inclusive. -/
def Ends (h : Nat → Prop) (n : Nat) : Prop := ¬ h 0 ∧ h n
def Tolerant (h : Nat → Prop) (n : Nat) : Prop := ∀ i, i < n → ¬ h i → ¬ h (i+1)
def Change (h : Nat → Prop) (i : Nat) : Prop := ¬ h i ∧ h (i+1)
def Growing (h : Nat → Prop) : Prop := ∀ i j, i ≤ j → h i → h j

theorem sorites (h : Nat → Prop) (n : Nat) (start : ¬ h 0) (tol : Tolerant h n) :
    ¬ h n := by
  induction n with
  | zero => exact start
  | succ n ih =>
    exact tol n (Nat.lt_succ_self _) (ih fun i hi => tol i (by omega))

theorem some_change (h : Nat → Prop) (n : Nat) (ends : Ends h n) :
    ∃ i, i < n ∧ Change h i := by
  apply Classical.byContradiction
  intro none
  apply sorites h n ends.1 _ ends.2
  exact fun i lt small big => none ⟨i, lt, small, big⟩

theorem reconstruct (h : Nat → Prop) (up : Growing h) (i : Nat) (cut : Change h i)
    (j : Nat) : h j ↔ i < j := by
  constructor
  · intro hj
    exact Nat.lt_of_not_ge fun le => cut.1 (up j i le hj)
  · exact fun lt => up (i+1) j lt cut.2

theorem unique_change (h : Nat → Prop) (up : Growing h) {i j : Nat}
    (a : Change h i) (b : Change h j) : i = j := by
  have h1 := (reconstruct h up i a (j+1)).mp b.2
  have h2 := (reconstruct h up j b (i+1)).mp a.2
  omega

variable {K : Type} (p : K → Nat → Prop)

def Definite (s : K → Prop) : Prop := ∀ k, s k
def DefHeap (i : Nat) : Prop := Definite (fun k => p k i)
def DefSmall (i : Nat) : Prop := Definite (fun k => ¬ p k i)
def Borderline (i : Nat) : Prop := ¬ DefHeap p i ∧ ¬ DefSmall p i
def Varies : Prop := ∃ k l i, p k i ∧ ¬ p l i
def Uniform (i : Nat) : Prop := Definite (fun k => Change (p k) i)

/-- Compare a supertrue existential with a supertrue instance. -/
theorem boundary_scope (n : Nat) (ends : ∀ k, Ends (p k) n) :
    Definite (fun k => ∃ i, i < n ∧ Change (p k) i) ∧
    Definite (fun k => ¬ Tolerant (p k) n) :=
  ⟨fun k => some_change _ n (ends k), fun k tol =>
    sorites (p k) n (ends k).1 tol (ends k).2⟩

theorem unanimous_iff (n : Nat) (base : K) (ends : ∀ k, Ends (p k) n)
    (up : ∀ k, Growing (p k)) :
    (∃ i, i < n ∧ Uniform p i) ↔ ¬ Varies p := by
  constructor
  · rintro ⟨i, _, same⟩ ⟨k, l, j, yes, no⟩
    exact no ((reconstruct _ (up l) i (same l) j).mpr
      ((reconstruct _ (up k) i (same k) j).mp yes))
  · intro agree
    obtain ⟨i, lt, cut⟩ := some_change _ _ (ends base)
    refine ⟨i, lt, fun k => ⟨fun yes => agree ⟨k, base, i, yes, cut.1⟩, ?_⟩⟩
    exact Classical.byContradiction fun no => agree ⟨base, k, i+1, cut.2, no⟩

/-- No step takes a definite nonheap straight to a definite heap. -/
theorem modest_tolerance (up : ∀ k, Growing (p k)) (diff : Varies p) (i : Nat) :
    DefSmall p i → ¬ DefHeap p (i+1) := by
  rintro small big
  obtain ⟨k, l, j, yes, no⟩ := diff
  have cut : Uniform p i := fun t => ⟨small t, big t⟩
  exact no ((reconstruct _ (up l) i (cut l) j).mpr
    ((reconstruct _ (up k) i (cut k) j).mp yes))

theorem gap (diff : Varies p) :
    ∃ i, Borderline p i ∧ Definite (fun k => p k i ∨ ¬ p k i) := by
  obtain ⟨k, l, i, yes, no⟩ := diff
  exact ⟨i, ⟨fun h => no (h l), fun h => h k yes⟩, fun _ => Classical.em _⟩

/-- With one fixed range of precisifications, definite heaphood has a boundary. -/
theorem higher_boundary (n : Nat) (base : K) (ends : ∀ k, Ends (p k) n)
    (up : ∀ k, Growing (p k)) (diff : Varies p) :
    ∃ i, i < n ∧ Borderline p i ∧ DefHeap p (i+1) := by
  have d : Ends (DefHeap p) n := ⟨fun all => (ends base).1 (all base), fun k => (ends k).2⟩
  obtain ⟨i, lt, small, big⟩ := some_change _ n d
  exact ⟨i, lt, ⟨small, fun s => modest_tolerance p up diff i s big⟩, big⟩

/-- Epistemic reading. One sharpening is actual and all are live alternatives. -/
theorem hidden_cut (n : Nat) (ends : ∀ k, Ends (p k) n)
    (up : ∀ k, Growing (p k)) (diff : Varies p) (actual : K) :
    ∃ i, i < n ∧ Change (p actual) i ∧ ¬ Uniform p i ∧
      ∀ j, Change (p actual) j → j = i := by
  obtain ⟨i, lt, cut⟩ := some_change _ n (ends actual)
  exact ⟨i, lt, cut, fun all => (unanimous_iff p n actual ends up).mp ⟨i, lt, all⟩ diff,
    fun _ c => unique_change _ (up actual) c cut⟩

def wheat (k : Bool) (i : Nat) : Prop := (if k then 1001 else 999) ≤ i

theorem wheat_ends (k : Bool) : Ends (wheat k) 1002 := by
  cases k <;> unfold Ends wheat <;> decide

theorem wheat_growing (k : Bool) : Growing (wheat k) :=
  fun _ _ le h => Nat.le_trans h le

theorem wheat_varies : Varies wheat :=
  ⟨false, true, 1000, show 999 ≤ 1000 by decide, show ¬ 1001 ≤ 1000 by decide⟩

theorem wheat_case :
    Borderline wheat 1000 ∧ DefHeap wheat 1001 ∧
    Definite (fun k => ∃ i, i < 1002 ∧ Change (wheat k) i) ∧
    ¬ (∃ i, i < 1002 ∧ Uniform wheat i) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_, (boundary_scope wheat _ wheat_ends).1,
    fun all => (unanimous_iff wheat _ false wheat_ends wheat_growing).mp all wheat_varies⟩
  · exact (show ¬ 1001 ≤ 1000 by decide) (h true)
  · exact h false (show 999 ≤ 1000 by decide)
  · intro k
    cases k <;> unfold wheat <;> decide

/-- If monotonicity is dropped, a shared crossing can coexist with disagreement. -/
def reversal (k : Bool) (i : Nat) : Prop := i = 1 ∨ (i = 2 ∧ k = true) ∨ 3 ≤ i

theorem monotonicity_matters :
    (∀ k, Ends (reversal k) 3) ∧ Uniform reversal 0 ∧ Varies reversal ∧
    ¬ Growing (reversal false) := by
  have no : ¬ reversal false 2 := by simp [reversal]
  refine ⟨fun k => ?_, fun k => ?_, ⟨true, false, 2, Or.inr (Or.inl ⟨rfl,rfl⟩), no⟩, ?_⟩
  · simp [Ends, reversal]
  · simp [Change, reversal]
  · exact fun up => no (up 1 2 (Nat.le_succ _) (Or.inl rfl))

end Reconstruction

end Philosophy.Arguments.Sorites
end
