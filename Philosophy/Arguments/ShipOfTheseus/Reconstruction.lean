module

public import Std

/-!
# Plutarch and Hobbes — The Ship of Theseus

If the ship rebuilt from the old planks is the original, how many repairs can the working ship
survive?
-/

@[expose] public section
namespace Philosophy.Arguments.ShipOfTheseus

namespace Reconstruction

-- Slots are indexed by replacement order. Each has its own old plank and new
-- plank. The reassembly occurs alongside the completely repaired vessel.
inductive Stage (n : Nat) where
  | afloat (k : Fin (n+1))
  | rebuilt
open Stage
variable {n : Nat} {U : Type}

def first (n : Nat) : Stage n := afloat ⟨0,Nat.zero_lt_succ _⟩
def last (n : Nat) : Stage n := afloat ⟨n,Nat.lt_succ_self _⟩
def before (i : Fin n) : Stage n := afloat i.castSucc
def after (i : Fin n) : Stage n := afloat i.succ
def changes : Stage n → Nat
  | afloat k => k.val
  | rebuilt => 0
def time : Stage n → Nat
  | afloat k => k.val
  | rebuilt => n
def plank (s : Stage n) (i : Fin n) : Fin n × Bool := (i,decide (i.val < changes s))
def stored (k : Fin (n+1)) (i : Fin n) : Prop := i.val < k.val

theorem inventory (k : Fin (n+1)) (i : Fin n) :
    (stored k i ↔ plank (afloat k) i ≠ (i,false)) ∧
    (¬stored k i ↔ plank (afloat k) i = (i,false)) := by
  by_cases e : i.val < k.val <;> simp [stored,plank,changes,e] <;> omega

theorem one_replacement (i j : Fin n) :
    plank (before i) j ≠ plank (after i) j ↔ j = i := by
  by_cases l : j.val < i.val <;> by_cases r : j.val < i.val+1 <;>
    simp [plank,before,after,changes,Fin.ext_iff,l,r] <;> omega

theorem reassembly (i : Fin n) :
    stored ⟨n,Nat.lt_succ_self _⟩ i ∧ plank rebuilt i = plank (first n) i ∧
    ∀ j, plank (last n) j ≠ plank rebuilt i := by
  refine ⟨i.isLt,rfl,?_⟩
  intro j
  simp [plank,last,changes,j.isLt]

theorem bound (s : Stage n) : changes s ≤ n := by
  cases s with
  | rebuilt => exact Nat.zero_le _
  | afloat k => exact Nat.le_of_lt_succ k.isLt

theorem same_layout (s t : Stage n) :
    (∀ i, plank s i = plank t i) ↔ changes s = changes t := by
  constructor
  · intro same
    have le (a b : Stage n) (eq : ∀ i, plank a i = plank b i) : changes a ≤ changes b := by
      apply Nat.le_of_not_gt
      intro lt
      let i : Fin n := ⟨changes b,Nat.lt_of_lt_of_le lt (bound a)⟩
      have h := eq i
      simp [plank,i,lt] at h
    exact Nat.le_antisymm (le s t same) (le t s (fun i => (same i).symm))
  · intro h i
    simp [plank,h]

-- Each proposed identity assigns a persisting object to each stage.
def separates (idOf : Stage n → U) : Prop :=
  ∀ s t, time s = time t → idOf s = idOf t → s = t
def restores (idOf : Stage n → U) : Prop :=
  ∀ s t, (∀ i, plank s i = plank t i) → idOf s = idOf t
def preserves (idOf : Stage n → U) (required : Fin n → Prop) : Prop :=
  ∀ i, required i → idOf (before i) = idOf (after i)

theorem separates_iff (idOf : Stage n → U) :
    separates idOf ↔ idOf (last n) ≠ idOf rebuilt := by
  constructor
  · intro h eq
    have bad := h (last n) rebuilt rfl eq
    cases bad
  · intro diff s t when eq
    cases s with
    | afloat a =>
      cases t with
      | afloat b => exact congrArg afloat (Fin.ext when)
      | rebuilt =>
        have atEnd : afloat a = last n := congrArg afloat (Fin.ext when)
        exact (diff (atEnd ▸ eq)).elim
    | rebuilt =>
      cases t with
      | afloat b =>
        have atEnd : afloat b = last n := congrArg afloat (Fin.ext when.symm)
        exact (diff (atEnd ▸ eq.symm)).elim
      | rebuilt => rfl

theorem transitive_repairs {idOf : Stage n → U} (keep : preserves idOf (fun _ => True)) :
    idOf (first n) = idOf (last n) := by
  suffices ∀ k (h : k ≤ n), idOf (first n) = idOf (afloat ⟨k,Nat.lt_succ_of_le h⟩) from
    this n (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro h
    exact (ih (Nat.le_of_succ_le h)).trans (keep ⟨k,h⟩ trivial)

theorem hobbes {idOf : Stage n → U} (coexist : separates idOf) (putBack : restores idOf) :
    ¬preserves idOf (fun _ => True) := by
  intro keep
  have original := putBack (first n) rebuilt (fun i => (reassembly i).2.1.symm)
  exact (separates_iff _).mp coexist ((transitive_repairs keep).symm.trans original)

-- Requiring just a subset of the steps is feasible precisely when some step
-- may break identity. The witness makes exactly the chosen cut.
def cut (i : Fin n) (s : Stage n) : Bool := decide (i.val < changes s)

theorem cut_step (i j : Fin n) : cut i (before j) = cut i (after j) ↔ j ≠ i := by
  by_cases l : i.val < j.val <;> by_cases r : i.val < j.val+1 <;>
    simp [cut,before,after,changes,Fin.ext_iff,l,r] <;> omega

theorem feasible_iff (req : Fin n → Prop) :
    (∃ idOf : Stage n → Bool, separates idOf ∧ restores idOf ∧ preserves idOf req) ↔
      ∃ i, ¬req i := by
  constructor
  · rintro ⟨f,sep,restore,steps⟩
    apply Classical.byContradiction
    intro no
    exact hobbes sep restore fun i _ => steps i (Classical.byContradiction fun h => no ⟨i,h⟩)
  · rintro ⟨i,breakHere⟩
    refine ⟨cut i,(separates_iff _).mpr ?_,?_,?_⟩
    · simp [cut,last,changes,i.isLt]
    · intro s t same
      simp [cut,(same_layout s t).mp same]
    · intro j h
      exact (cut_step _ _).mpr fun e => breakHere (e ▸ h)

-- Two coherent but incompatible assignments.
def lineage : Stage n → Bool
  | afloat _ => true
  | rebuilt => false

theorem continuity (n : Nat) :
    separates (lineage (n := n)) ∧ preserves lineage (fun _ : Fin n => True) ∧
    ¬restores (lineage (n := n)) := by
  refine ⟨(separates_iff _).mpr (by simp [last,lineage]),fun _ _ => rfl,?_⟩
  intro h
  have bad := h (first n) rebuilt (fun i => (reassembly i).2.1.symm)
  contradiction

theorem material (nonempty : 0 < n) :
    separates (changes (n := n)) ∧ restores (changes (n := n)) ∧
    ∀ i : Fin n, changes (before i) ≠ changes (after i) :=
  ⟨(separates_iff _).mpr (Nat.ne_of_gt nonempty),
    fun s t => (same_layout s t).mp,fun i => Nat.ne_of_lt (Nat.lt_succ_self i.val)⟩

-- Count disagreements among the first m slots. Positions above either repair
-- count are still old in both, and those below both counts are new in both.
def mismatches (a b : Nat) : Nat → Nat
  | 0 => 0
  | m+1 =>
    mismatches a b m + if decide (m < a) = decide (m < b) then 0 else 1

theorem tally_at (s t : Stage n) (i : Fin n) :
    mismatches (changes s) (changes t) (i.val+1) =
      mismatches (changes s) (changes t) i.val +
        if plank s i = plank t i then 0 else 1 := by
  simp [mismatches,plank]

theorem mismatch_count (a b m : Nat) :
    mismatches a b m = (min m a - min m b) + (min m b - min m a) := by
  induction m with
  | zero => simp [mismatches]
  | succ m ih =>
    rw [mismatches,ih]
    by_cases left : m < a <;> by_cases right : m < b <;> simp [left,right] <;> omega

def tolerates (q : Nat) (s t : Stage n) : Prop := mismatches (changes s) (changes t) n ≤ q

theorem difference (q : Nat) (s t : Stage n) :
    tolerates q s t ↔ changes s - changes t + (changes t - changes s) ≤ q := by
  simp [tolerates,mismatch_count,Nat.min_eq_right (bound s),Nat.min_eq_right (bound t)]

theorem transitive_iff (n q : Nat) :
    (∀ s t u : Stage n, tolerates q s t → tolerates q t u → tolerates q s u) ↔
    q = 0 ∨ n ≤ q := by
  constructor
  · intro chain
    by_cases zero : q = 0
    · exact .inl zero
    right
    apply Nat.le_of_not_gt
    intro small
    let middle : Stage n := afloat ⟨q,Nat.lt_succ_of_lt small⟩
    let beyond : Stage n := afloat ⟨q+1,Nat.lt_succ_of_le small⟩
    have left : tolerates q (first n) middle := by simp [difference,first,middle,changes]
    have next : tolerates q middle beyond := by
      simp [difference,middle,beyond,changes]
      omega
    have bad := chain _ _ _ left next
    simp [difference,first,beyond,changes] at bad
    omega
  · intro cond s t u h k
    rw [difference] at h k ⊢
    have hs := bound s
    have hu := bound u
    omega

theorem partial_overlap :
    tolerates 1 (first 2) (afloat ⟨1,by decide⟩) ∧
    tolerates 1 (afloat ⟨1,by decide⟩) (last 2) ∧
    ¬tolerates 1 (first 2) (last 2) := by
  simp [difference,first,last,changes]

end Reconstruction

end Philosophy.Arguments.ShipOfTheseus
end
