module

public import Philosophy.Arguments.Utility.Reconstruction

/-!
# Mill — The proof of utility

For Mill, does the same gain have the same value with a different recipient?
-/

@[expose] public section
namespace Philosophy.Arguments.Utility

namespace Comparison

open Reconstruction

def Standing (f : Score) := Gain f ∧ ∀ x y, f [x,y] = f [y,x]
def EqualUnits (f : Score) := Gain f ∧ Transfer f

theorem live :
    Standing List.sum ∧ Standing priority ∧ EqualUnits List.sum ∧ ¬ EqualUnits priority := by
  have g := ((total_iff _).mp compatible.2.2).1
  exact ⟨⟨g,fun x y => by simp [Nat.add_comm]⟩,
    ⟨priority_gain,fun _ _ => priority_anonymous (.swap ..)⟩,g_pair g,fun h => rival.2.2.2.1 h.2⟩
  where g_pair (g : Gain List.sum) : EqualUnits List.sum := ⟨g,compatible.2.1⟩

theorem count (f : Score) (h : EqualUnits f) (a b x y : Nat) :
    (f [a+x,b] = f [a,b+y] ↔ x = y) ∧
    (f [a+x,b] > f [a,b+y] ↔ x > y) := by
  have k := (total_iff f).mpr h
  have i := k [a+x,b] [a,b+y] rfl
  have j := k [a,b+y] [a+x,b] rfl
  simp only [List.sum_cons,List.sum_nil] at i j
  omega

-- A position-neutral gain for the worse-off member of a pair.
def floorBonus (xs : List Nat) := xs.sum + match xs with
  | [a,b] => min a b
  | _ => 0

theorem stands : Standing floorBonus := by
  constructor
  · intro u v x
    cases u with
    | nil =>
      cases v with
      | nil => simp [floorBonus]
      | cons b v => cases v <;> simp [floorBonus] <;> omega
    | cons a u =>
      cases u <;> cases v <;> simp [floorBonus] <;> omega
  · intro x y
    simp [floorBonus]
    omega

theorem same_unit (a b x : Nat) (pos : x > 0) :
    (∀ f, Standing f → f [a+x,b] = f [a,b+x]) ↔ a = b := by
  constructor
  · intro tie
    have h := tie _ stands
    simp [floorBonus] at h
    omega
  · rintro rfl f h
    exact h.2 _ _

-- Prior evidence probe. X and Y report a double step.
def evidence (X Y : Prop) := X ∨ ¬ Y

theorem anchors (X Y : Prop) (same : X ↔ Y) :
    (evidence X Y ↔ X ∨ ¬ X) ∧ (¬ X → evidence X Y) ∧ (X → evidence X Y) := by
  exact ⟨⟨fun h => h.imp id (fun n x => n (same.mp x)),
    fun h => h.imp id (fun n y => n (same.mpr y))⟩,
    fun n => Or.inr (fun y => n (same.mpr y)), Or.inl⟩

theorem constructive_cost :
    (∀ X Y : Prop, (X ↔ Y) → evidence X Y) ↔ (∀ X : Prop, X ∨ ¬ X) :=
  ⟨fun rule X => rule X X Iff.rfl,
   fun h X Y k => (anchors X Y k).1.mpr (h X)⟩

theorem anonymous :
    (∀ f, Standing f → f [0,3] < f [0,4]) ∧
    (∀ f, Standing f → f [3,2] = f [2,3]) ∧
    ¬ (∀ f, Standing f → f [1,3] = f [0,4]) ∧
    ¬ (∀ f, Standing f → f [1,3] > f [0,4]) ∧
    ¬ (∀ f, Standing f → f [1,3] < f [0,5]) :=
  ⟨fun _ h => h.1 [0] [] 3,fun _ h => h.2 _ _,
   fun h => (by decide : priority [1,3] ≠ priority [0,4]) (h _ live.2.1),
   fun h => (by decide : ¬ [1,3].sum > ([0,4] : List Nat).sum) (h _ live.1),
   fun h => (by decide : ¬ priority [1,3] < priority [0,5]) (h _ live.2.1)⟩

theorem arithmetic :
    (∀ f, EqualUnits f → f [0,3] < f [0,4]) ∧
    (∀ f, EqualUnits f → f [3,2] = f [2,3]) ∧
    (∀ f, EqualUnits f → f [1,3] = f [0,4]) ∧
    (∀ f, EqualUnits f → ¬ f [1,3] > f [0,4]) ∧
    (∀ f, EqualUnits f → f [1,3] < f [0,5]) := by
  have tie (f) (h : EqualUnits f) := (count f h 0 3 1 1).1.mpr rfl
  refine ⟨fun _ h => h.1 [0] [] 3,fun f h => (count f h 2 2 1 1).1.mpr rfl,
    tie,fun f h => by rw [tie f h]; exact Nat.lt_irrefl _,?_⟩
  intro f h
  rw [tie f h]
  exact h.1 [0] [] 4

def FiniteReading (R : Score → Prop) :=
  (¬ ∀ f h l, R f → 0 < h → 0 < l → f [h,0] = f [0,l]) ∧
  (∀ f h l, R f → 0 < l → 2*l < h → f [h,0] > f [0,2*l]) ∧
  (¬ ∀ f h l, R f → 0 < l → 2*l < h → f [h,0] > f [0,4*l])

theorem finite_test (R : Score → Prop) (incl : R List.sum)
    (restr : ∀ f, R f → Standing f) : FiniteReading R := by
  refine ⟨fun h => (by decide : ([3,0] : List Nat).sum ≠ [0,1].sum)
    (h _ 3 1 incl (by decide) (by decide)),?_,
    fun h => (by decide : ¬ ([3,0] : List Nat).sum > [0,4*1].sum)
      (h _ 3 1 incl (by decide) (by decide))⟩
  intro f x y r _ e
  have s := restr f r
  rw [s.2 x 0]
  exact compare_chain (fun z => f [0,z]) (fun n => s.1 [0] [] n) _ _ e

theorem finite_results : FiniteReading Standing ∧ FiniteReading EqualUnits := by
  refine ⟨finite_test _ live.1 (fun _ h => h),finite_test _ live.2.2.1 ?_⟩
  intro f h
  refine ⟨h.1,fun x y => ?_⟩
  have a := ((total_iff _).mpr h) [x,y] [y,x] rfl
  have b := ((total_iff _).mpr h) [y,x] [x,y] rfl
  simp only [List.sum_cons,List.sum_nil] at a b
  omega

-- The competing policy uses an ordered pair of totals. Ordinary
-- same-kind allocations use just the lower coordinate.
abbrev Value := Nat × Nat
def above (x y : Value) := x.1 > y.1 ∨ (x.1 = y.1 ∧ x.2 > y.2)
def rate (f : Score) (a b : Value) : Value := (f [a.1,b.1], f [a.2,b.2])
def low (k : Nat) : Value := (0,k)
def high (k : Nat) : Value := (k,0)

theorem lexical (f : Score) (h : EqualUnits f) (n : Nat) :
    above (rate f (high 1) (low 0)) (rate f (low 0) (low n)) := by
  left
  exact h.1 [] [0] 0

theorem ordinary (f : Score) (a b c d : Nat) :
    (above (rate f (low a) (low b)) (rate f (low c) (low d)) ↔ f [a,b] > f [c,d]) ∧
    (rate f (low a) (low b) = rate f (low c) (low d) ↔ f [a,b] = f [c,d]) := by
  simp [above,rate,low]

theorem lexical_checks :
    (∀ f, EqualUnits f → above (rate f (low 0) (low 4)) (rate f (low 0) (low 3))) ∧
    (∀ f, EqualUnits f → rate f (low 3) (low 2) = rate f (low 2) (low 3)) ∧
    (∀ f, EqualUnits f → rate f (low 1) (low 3) = rate f (low 0) (low 4)) ∧
    (∀ f, EqualUnits f → ¬ above (rate f (low 1) (low 3)) (rate f (low 0) (low 4))) ∧
    (∀ f, EqualUnits f → above (rate f (low 0) (low 5)) (rate f (low 1) (low 3))) ∧
    (¬ ∀ f x, EqualUnits f → (x = low 1 ∨ x = high 1) →
        rate f x (low 0) = rate f (low 0) (low 1)) ∧
    (∀ f, EqualUnits f → above (rate f (high 1) (low 0)) (rate f (low 0) (low 2))) ∧
    (∀ f, EqualUnits f → above (rate f (high 1) (low 0)) (rate f (low 0) (low 4))) := by
  obtain ⟨a,b,c,d,e⟩ := arithmetic
  exact ⟨fun f h => (ordinary ..).1.mpr (a f h),
    fun f h => (ordinary ..).2.mpr (b f h),fun f h => (ordinary ..).2.mpr (c f h),
    fun f h k => d f h ((ordinary ..).1.mp k),fun f h => (ordinary ..).1.mpr (e f h),
    fun k => (by decide : rate List.sum (high 1) (low 0) ≠ rate List.sum (low 0) (low 1))
      (k _ _ live.2.2.1 (Or.inr rfl)),fun f h => lexical f h 2,fun f h => lexical f h 4⟩

theorem bounded (f : Score) (h : EqualUnits f) (limit : Nat) :
    (∀ n, n ≤ limit → f [limit+1,0] > f [0,n]) ∧
    (∀ k : Nat, ∃ n, f [k,0] < f [0,n]) := by
  have inc : ∀ n, f [0,n] < f [0,n+1] := fun _ => h.1 [0] [] _
  have same (k) : f [k,0] = f [0,k] := by
    simpa using (count f h 0 0 k k).1.mpr rfl
  exact ⟨fun n e => by rw [same]; exact compare_chain _ inc _ _ (by omega),
    fun k => ⟨k+1,by rw [same]; exact inc _⟩⟩

theorem spread (f : Score) (h : EqualUnits f) :
    f [3,0,0] > f [0,2,0] ∧ f [3,0,0] > f [0,0,2] ∧
    f [3,0,0] < f [0,2,2] ∧
    above (f [1,0,0],f [0,0,0]) (f [0,0,0],f [0,2,2]) := by
  have lt (xs ys : List Nat) (len : xs.length = ys.length) (d : xs.sum < ys.sum) :
      f xs < f ys := by
    exact Nat.lt_of_not_le (fun e => Nat.not_le_of_lt d (((total_iff f).mpr h) ys xs len.symm |>.mp e))
  exact ⟨lt _ _ rfl (by decide),lt _ _ rfl (by decide),lt _ _ rfl (by decide),
    Or.inl (h.1 [] [0,0] 0)⟩

end Comparison

end Philosophy.Arguments.Utility
end
