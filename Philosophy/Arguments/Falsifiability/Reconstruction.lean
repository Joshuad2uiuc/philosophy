module

public import Std

/-!
# Popper — Falsifiability

Can a finite sequence of tests settle whether every case passes when there are infinitely many
cases?
-/

@[expose] public section
namespace Philosophy.Arguments.Falsifiability

namespace Reconstruction

universe u
variable {X : Type u}

abbrev World (X : Type u) := X → Bool

def Law (w : World X) := ∀ x, w x = true
def Violation (w : World X) := ∃ x, w x = false

-- Data outside the tested list are never consulted. This representation
-- guarantees that the dossier has at least one compatible completion.
def Fits (xs : List X) (data w : World X) := ∀ x ∈ xs, w x = data x

def Forces (xs : List X) (data : World X) (claim : World X → Prop) :=
  ∀ w, Fits xs data w → claim w

theorem self_fits (xs : List X) (data : World X) : Fits xs data data :=
  fun _ _ => rfl

theorem law_dual (w : World X) : ¬ Law w ↔ Violation w := by
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun no => h (fun x => by
      cases h' : w x with
      | true => rfl
      | false => exact (no ⟨x,h'⟩).elim)
  · exact fun ⟨x,hx⟩ law => Bool.noConfusion (hx.symm.trans (law x))

theorem verification_iff (xs : List X) (d : World X) :
    Forces xs d Law ↔ (∀ x, x ∈ xs) ∧ (∀ x ∈ xs, d x = true) := by
  constructor
  · intro force
    refine ⟨?_, fun x _ => force d (self_fits xs d) x⟩
    intro x
    classical
    let alternative := fun y => if y ∈ xs then d y else false
    have fit : Fits xs d alternative := fun y hy => by simp [alternative,hy]
    have actual := force alternative fit x
    by_cases hx : x ∈ xs
    · exact hx
    · simp [alternative,hx] at actual
  · rintro ⟨cover,pass⟩ w fit x
    exact (fit x (cover x)).trans (pass x (cover x))

theorem refutation_iff (xs : List X) (d : World X) :
    Forces xs d (fun w => ¬ Law w) ↔ ∃ x ∈ xs, d x = false := by
  constructor
  · intro refuted
    apply Classical.byContradiction
    intro no
    apply refuted (fun _ => true) _ (fun _ => rfl)
    intro x hx
    cases h : d x with
    | true => rfl
    | false => exact (no ⟨x,hx,h⟩).elim
  · rintro ⟨x,mem,h⟩ w fit
    exact (law_dual w).mpr ⟨x,(fit x mem).trans h⟩

theorem existential_asymmetry (xs : List X) (d : World X) :
    (Forces xs d Violation ↔ ∃ x ∈ xs, d x = false) ∧
    (Forces xs d (fun w => ¬ Violation w) ↔ (∀ x, x ∈ xs) ∧ (∀ x ∈ xs, d x = true)) := by
  rw [← refutation_iff, ← verification_iff]
  simp [Forces, ← law_dual]

-- An open sequence of tests can eventually expose each counterinstance.
theorem eventual_refutation (w : World Nat) :
    ¬ Law w ↔ ∃ n, Forces (List.range n) w (fun v => ¬ Law v) := by
  rw [law_dual]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x+1, (refutation_iff _ _).mpr ⟨x,List.mem_range.mpr (Nat.lt_succ_self x),hx⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨x,_,hx⟩ := (refutation_iff _ _).mp h
    exact ⟨x,hx⟩

-- A finite decision procedure may choose the next test after seeing
-- the outcome of the current one. Both branches may stop independently.
inductive Plan (X : Type u) where
  | stop (verdict : Bool)
  | ask (x : X) (pass fail : Plan X)

def run : Plan X → World X → Bool
  | .stop answer, _ => answer
  | .ask x yes no, w => if w x then run yes w else run no w

def passPath : Plan X → List X
  | .stop _ => []
  | .ask x yes _ => x :: passPath yes

def Accurate (p : Plan X) := ∀ w, run p w = true ↔ Law w

theorem pass_path_invariant (p : Plan X) (w : World X)
    (fits : Fits (passPath p) (fun _ => true) w) :
    run p w = run p (fun _ => true) := by
  induction p with
  | stop => rfl
  | ask x yes no ih _ =>
    have hx : w x = true := fits x List.mem_cons_self
    have tail : Fits (passPath yes) (fun _ => true) w :=
      fun y h => fits y (List.mem_cons_of_mem _ h)
    simp [run,hx,ih tail]

theorem every_accurate_path_covers (p : Plan X) (correct : Accurate p) :
    ∀ x, x ∈ passPath p := by
  have verifies : Forces (passPath p) (fun _ => true) Law := by
    intro w h
    apply (correct w).mp
    rw [pass_path_invariant p w h]
    exact (correct _).mpr (fun _ => rfl)
  exact ((verification_iff _ _).mp verifies).1

def checkAll : List X → Plan X
  | [] => .stop true
  | x :: xs => .ask x (checkAll xs) (.stop false)

theorem check_all_correct (xs : List X) (w : World X) :
    run (checkAll xs) w = true ↔ ∀ x ∈ xs, w x = true := by
  induction xs with
  | nil => simp [checkAll,run]
  | cons x xs ih =>
    cases hx : w x <;> simp [checkAll,run,hx,ih]

theorem adaptive_decision_iff :
    (∃ p : Plan X, Accurate p) ↔ ∃ xs : List X, ∀ x, x ∈ xs := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨passPath p,every_accurate_path_covers p hp⟩
  · rintro ⟨xs,cover⟩
    refine ⟨checkAll xs,fun w => ?_⟩
    rw [check_all_correct]
    exact ⟨fun h x => h x (cover x), fun h x _ => h x⟩

theorem open_domain : ¬ ∃ p : Plan Nat, Accurate p := by
  rw [adaptive_decision_iff]
  rintro ⟨xs,cover⟩
  have bound : ∀ n ∈ xs, n ≤ xs.sum := by
    clear cover
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro y hy
      rw [List.sum_cons]
      rcases List.mem_cons.mp hy with rfl | h
      · omega
      · have u := ih _ h
        omega
  exact Nat.not_succ_le_self _ (bound _ (cover (xs.sum+1)))

theorem census : Accurate (checkAll [false,true]) := by
  intro w
  rw [check_all_correct]
  simp [Law,Bool.forall_bool]

-- A structural constraint on admissible worlds changes the verification
-- problem without changing the size of the domain.
def Persistent (w : World Nat) : Prop :=
  ∀ i j, i ≤ j → w i = true → w j = true

theorem persistent_shortcut (w : World Nat) (background : Persistent w) :
    w 0 = true ↔ Law w :=
  ⟨fun pass x => background 0 x (Nat.zero_le _) pass, fun law => law 0⟩

-- Separate a report from the underlying fact about a single named case.
def OneMistake (actual : Bool) (reports : Nat → Bool) :=
  ∀ i j, reports i ≠ actual → reports j ≠ actual → i = j

theorem one_bad_report_compatible :
    ∃ reports, OneMistake true reports ∧ reports 0 = false ∧ reports 1 = true := by
  refine ⟨fun i => decide (i ≠ 0), ?_, rfl, rfl⟩
  intro i j hi hj
  simp at hi hj
  exact hi.trans hj.symm

theorem replicated_refutation (w : World X) (x : X) (reports : Nat → Bool)
    (bound : OneMistake (w x) reports) (i j : Nat) (different : i ≠ j)
    (first : reports i = false) (second : reports j = false) : ¬ Law w := by
  intro law
  exact different (bound i j (by simp [first,law x]) (by simp [second,law x]))

theorem systematic_error :
    ∃ w : World Nat, Law w ∧ ∀ i, (!(w i)) = false :=
  ⟨fun _ => true, fun _ => rfl, fun _ => rfl⟩

end Reconstruction

end Philosophy.Arguments.Falsifiability
end
