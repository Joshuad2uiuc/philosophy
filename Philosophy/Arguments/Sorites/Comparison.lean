module

public import Philosophy.Arguments.Sorites.Reconstruction

/-!
# The sorites — Where does the heap end?

A single adjacent comparison can warrant a further denial without licensing the whole sequence.
-/

@[expose] public section
namespace Philosophy.Arguments.Sorites

namespace Comparison
open Reconstruction

-- Coordinate i stands for 1+i grains. Thus the zero coordinate already
-- contains one grain. A cut is the index of the last nonheap.
def heap (cut i : Nat) := cut < i
def step (f : Nat → Nat) (i : Nat) := ¬ heap (f i) i → ¬ heap (f i) (i+1)
def link (f : Nat → Nat) (i : Nat) :=
  ¬ heap (f i) (i+1) → ¬ heap (f (i+1)) (i+1)

theorem local_step (c i : Nat) :
    (¬ heap c i → ¬ heap c (i+1)) ↔ c ≠ i := by
  unfold heap
  omega

theorem static (c n : Nat) (h : c < n) :
    Ends (heap c) n ∧ Growing (heap c) ∧ ¬ Tolerant (heap c) n := by
  have start : ¬ heap c 0 := Nat.not_lt_zero c
  exact ⟨⟨start,h⟩,fun _ _ le yes => Nat.lt_of_lt_of_le yes le,
    fun tol => sorites _ _ start tol h⟩

theorem pass (f : Nat → Nat) (n : Nat)
    (each : ∀ i, i < n → step f i)
    (sent : ∀ i, i < n → link f i) : ¬ heap (f n) n := by
  apply sorites (fun i => heap (f i) i) n (Nat.not_lt_zero _)
  exact fun i h prev => sent i h (each i h prev)

theorem break_in_chain (f : Nat → Nat) (n : Nat) (endpt : f n < n)
    (each : ∀ i, i < n → step f i) :
    ∃ i, i < n ∧ ¬ heap (f i) (i+1) ∧ heap (f (i+1)) (i+1) := by
  apply Classical.byContradiction
  intro no
  exact pass f n each (fun i h d g => no ⟨i,h,d,g⟩) endpt

def respects (required : Nat → Prop) (c : Nat) :=
  ∀ i, required i → (¬ heap c i → ¬ heap c (i+1))

theorem admissible (required : Nat → Prop) (c : Nat) :
    respects required c ↔ ¬ required c := by
  exact ⟨fun h f => (local_step c c).1 (h c f) rfl,
    fun n i f => (local_step c i).2 (fun eq => n (eq.symm ▸ f))⟩

theorem common_time (required : Nat → Prop) (n : Nat) :
    (∃ c, c < n ∧ respects required c) ↔ ∃ i, i < n ∧ ¬ required i := by
  simp only [admissible]

-- One property can map each permitted focus to a different extension.
def swivel (n i : Nat) := if i = 0 then n-1 else 0
theorem separate_times (n : Nat) (h : 2 ≤ n) :
    (∀ i, swivel n i < n) ∧ (∀ i, i < n → step (swivel n) i) ∧
    ¬ link (swivel n) 0 := by
  simp only [swivel,step,heap,link]
  grind

structure Rule where
  grounds : Bool → Bool → Prop
  transition : Nat → Nat → Prop

def accepted : Rule := ⟨fun _ a => a = true,fun _ _ => True⟩
def salient : Rule := ⟨fun s _ => s = true,fun _ _ => True⟩

-- The antecedent includes the actual denial whether or not already accepted.
def allow (r : Rule) (s a : Bool) (c i : Nat) :=
  r.grounds s a → (¬ heap c i → ¬ heap c (i+1))

def warrants (r : Rule) (s a : Bool) :=
  ∀ n c i, c < n → i < n → allow r s a c i → ¬ heap c i → ¬ heap c (i+1)

theorem local_iff (r : Rule) (s a : Bool) : warrants r s a ↔ r.grounds s a := by
  constructor
  · intro h
    exact Classical.byContradiction fun no =>
      h 3 1 1 (by decide) (by decide) (fun k => (no k).elim)
        (by simp [heap]) (by simp [heap])
  exact fun h _ _ _ _ _ ok => ok h

theorem possible (r : Rule) (s a : Bool) :
    2 < (3:Nat) ∧ allow r s a 2 1 ∧ ¬ heap 2 1 ∧ ¬ heap 2 2 := by
  simp [allow,heap]

def reuse (r : Rule) :=
  ∀ n c d i, c < n → d < n → 0 < i → i < n → r.transition c d →
    ¬ heap c i → allow r true false d i → ¬ heap d i

def carry (r : Rule) :=
  ∀ n c d i, c < n → d < n → i+2 ≤ n → r.transition c d →
    (heap c i ↔ heap c (i+1)) → (heap c (i+1) ↔ heap d (i+1)) →
    (heap d (i+1) ↔ heap d (i+2)) → ¬ heap c i → ¬ heap d (i+2)

def once := ∀ n c, c < n → ∃ i, i < n ∧ Change (heap c) i
def series (r : Rule) (n : Nat) (f : Nat → Nat) :=
  (∀ i, f i < n) ∧ (∀ i, i < n → step f i) ∧
  ∀ i, i < n → r.transition (f i) (f (i+1))
def many (r : Rule) :=
  ∀ n, 2 ≤ n → ∀ f, series r n f → ∀ i, i < n → link f i

theorem static_witness : once :=
  fun n c h => some_change (heap c) n (static c n h).1

theorem moving (r : Rule) (moves : r.transition 1 0) (rest : r.transition 0 0) :
    ¬ reuse r ∧ carry r ∧ once ∧ ¬ many r := by
  refine ⟨?_,?_,static_witness,?_⟩
  · intro h
    exact h 3 1 0 1 (by decide) (by decide) (by decide) (by decide) moves
      (by simp [heap]) (by simp [allow,heap]) (by simp [heap])
  · exact fun _ _ _ _ _ _ _ _ a b c no yes => no (a.mpr (b.mpr (c.mpr yes)))
  intro h
  let f (i : Nat) := if i = 0 then 1 else 0
  have ex : series r 2 f := by
    refine ⟨by simp [f]; grind,?_,?_⟩
    · simp [step,f,heap]
      grind
    intro i hi
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl|rfl
    · exact moves
    · exact rest
  exact pass f 2 ex.2.1 (h 2 (by decide) f ex) (by simp [heap,f])

theorem together (r : Rule) (refl : r.transition 2 2) :
    2 < (3:Nat) ∧ r.transition 2 2 ∧
    (heap 2 0 ↔ heap 2 1) ∧ (heap 2 1 ↔ heap 2 2) ∧ ¬ heap 2 0 ∧ ¬ heap 2 2 := by
  simp [heap,refl]

theorem first :
    warrants accepted true true ∧ ¬ warrants accepted true false ∧
    warrants accepted false true ∧ ¬ warrants accepted false false ∧
    ¬ reuse accepted ∧ carry accepted ∧ once ∧ ¬ many accepted := by
  exact ⟨(local_iff _ _ _).2 rfl,fun h => Bool.noConfusion ((local_iff _ _ _).1 h),
    (local_iff _ _ _).2 rfl,fun h => Bool.noConfusion ((local_iff _ _ _).1 h),moving _ trivial trivial⟩

theorem second :
    warrants salient true true ∧ warrants salient true false ∧
    ¬ warrants salient false true ∧ ¬ warrants salient false false ∧
    ¬ reuse salient ∧ carry salient ∧ once ∧ ¬ many salient := by
  exact ⟨(local_iff _ _ _).2 rfl,(local_iff _ _ _).2 rfl,
    fun h => Bool.noConfusion ((local_iff _ _ _).1 h),
    fun h => Bool.noConfusion ((local_iff _ _ _).1 h),moving _ trivial trivial⟩

def close (a b : Nat) := a ≤ b+1 ∧ b ≤ a+1
def incremental : Rule := ⟨fun s _ => s = true,close⟩
def timed (cut : Nat → Nat) (time i : Nat) := heap (cut time) i
def jump (j t : Nat) := if t ≤ j then j+1 else j

theorem third :
    warrants incremental true true ∧ warrants incremental true false ∧
    ¬ warrants incremental false true ∧ ¬ warrants incremental false false ∧
    ¬ reuse incremental ∧ carry incremental ∧ once ∧ ¬ many incremental := by
  exact ⟨(local_iff _ _ _).2 rfl,(local_iff _ _ _).2 rfl,
    fun h => Bool.noConfusion ((local_iff _ _ _).1 h),
    fun h => Bool.noConfusion ((local_iff _ _ _).1 h),moving _ (by simp [incremental,close]) (by simp [incremental,close])⟩

theorem one_shift (n j : Nat) (room : j+1 < n) :
    series incremental n (jump j) ∧
    (∀ i, link (jump j) i ↔ i ≠ j) ∧
    (∀ i, i < n → (timed (jump j) i i ↔ timed (jump j) i (i+1))) ∧
    ¬ timed (jump j) j (j+1) ∧ timed (jump j) (j+1) (j+1) := by
  simp only [series,step,link,timed,jump,incremental,close,heap]
  grind

theorem forced_shift (n : Nat) (f : Nat → Nat) (valid : series incremental n f) :
    ∃ i, i+1 < n ∧ f i = i+1 ∧ f (i+1) = i ∧ ¬ link f i := by
  obtain ⟨i,_,no,yes⟩ := break_in_chain f n (valid.1 n) valid.2.1
  have bound := valid.1 i
  have gap : close (f i) (f (i+1)) := valid.2.2 i (by unfold heap at no; omega)
  unfold heap at no yes
  unfold close at gap
  exact ⟨i,by omega,by omega,by omega,fun h => h no yes⟩

theorem shared_time (n t : Nat) (f : Nat → Nat) (bound : f t < n) :
    ∃ i, i < n ∧ ¬ timed f t i ∧ timed f t (i+1) :=
  static_witness n (f t) bound

theorem stranded (n : Nat) :
    ¬ ∃ f, series incremental n f ∧ (∀ i, i < n → link f i) := by
  rintro ⟨f,h,k⟩
  exact pass f n h.2.1 k (h.1 n)

-- Both inclusion and exclusion can be forced by many simultaneous
-- comparisons even before the exact cutoff has been supplied.
theorem one_open (n j : Nat) (h : j < n) (c : Nat) :
    (c < n ∧ respects (fun i => i < n ∧ i ≠ j) c) ↔ c = j := by
  rw [admissible]
  omega

-- At question t the speaker keeps the current comparison and up to k
-- preceding comparisons salient. Remembering a similarity leaves open
-- which of the two common verdicts the pair gets on a new occasion.
def window (k n : Nat) (f : Nat → Nat) :=
  (∀ i, f i < n) ∧
  ∀ t, t < n → ∀ i, i ≤ t → t ≤ i + k → f t ≠ i

theorem memory_cost (k n : Nat) (f : Nat → Nat) (h : window k n f) :
    ∃ i, i+1 < n ∧ ¬ link f i ∧ f (i+1) + (k+1) ≤ f i := by
  have st : ∀ i, i < n → step f i :=
    fun i lt => (local_step _ _).2 (h.2 i lt i (by omega) (by omega))
  obtain ⟨i,_,no,yes⟩ := break_in_chain f n (h.1 n) st
  have bound := h.1 i
  unfold heap at no yes
  have lt : i+1 < n := by omega
  have prior := h.2 (i+1) lt (f (i+1)) (by omega)
  have far : ¬ (i+1 ≤ f (i+1) + k) := fun w => prior w rfl
  exact ⟨i,lt,fun x => x no yes,by omega⟩

def limit (d : Nat) (f : Nat → Nat) :=
  ∀ i, f i ≤ f (i+1) + d ∧ f (i+1) ≤ f i + d
def delayed (k t : Nat) := if t ≤ k then k+1 else 0

theorem span (k n d : Nat) :
    (∃ f, window k n f ∧ limit d f) ↔ k+1 < n ∧ k+1 ≤ d := by
  constructor
  · rintro ⟨f,h,b⟩
    obtain ⟨i,_,_,drop⟩ := memory_cost k n f h
    have := h.1 i
    have := (b i).1
    omega
  rintro ⟨room,allowed⟩
  refine ⟨delayed k,?_⟩
  simp only [window,delayed,limit]
  grind

theorem previous :
    window 1 3 (delayed 1) ∧ ¬ link (delayed 1) 1 ∧
    ¬ ∃ n f, window 1 n f ∧ limit 1 f := by
  refine ⟨?_,?_,?_⟩
  · simp only [window,delayed]
    grind
  · simp [link,heap,delayed]
  rintro ⟨n,f,h,b⟩
  have bad := ((span 1 n 1).1 ⟨f,h,b⟩).2
  omega
end Comparison

end Philosophy.Arguments.Sorites
end
