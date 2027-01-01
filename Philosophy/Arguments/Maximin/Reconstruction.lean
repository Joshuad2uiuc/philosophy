module

public import Std

/-!
# Rawls — Maximin in the original position

When choosing institutions without knowing your place, should you protect the worst position or
give each person’s position an equal chance?
-/

@[expose] public section
namespace Philosophy.Arguments.Maximin

namespace Reconstruction

/- A position can be repeated in a list. Drawing one entry uniformly
   represents any finitely supported rational lottery. -/
abbrev Plan (S : Type) := S → Nat
abbrev Beliefs (S : Type) := List S → Prop
variable {S : Type}

def sum (u : Plan S) : List S → Nat
  | [] => 0
  | s :: ss => u s + sum u ss

def bounded (u : Plan S) := ∃ b, ∀ s, u s ≤ b

-- Comparison by all guaranteed rational thresholds n/d, d > 0.
def floorAt (u : Plan S) (n d : Nat) := ∀ s, n ≤ d * u s
def secure (C : Beliefs S) (u : Plan S) (n d : Nat) :=
  ∀ xs, C xs → n * xs.length ≤ d * sum u xs

def Maximin (u v : Plan S) :=
  ∀ n d, 0 < d → floorAt v n d → floorAt u n d

def Robust (C : Beliefs S) (u v : Plan S) :=
  ∀ n d, 0 < d → secure C v n d → secure C u n d

def Worst (u : Plan S) (x : S) := ∀ y, u x ≤ u y

theorem minima {u v : Plan S} {x y : S} (a : Worst u x) (b : Worst v y) :
    Maximin u v ↔ v y ≤ u x := by
  constructor
  · intro h
    simpa using h (v y) 1 (by decide) (fun s => by simpa using b s) x
  intro h n d _ lower s
  exact Nat.le_trans (lower y) (Nat.mul_le_mul_left d (Nat.le_trans h (a s)))

theorem sum_lower {u : Plan S} {n d : Nat} (h : floorAt u n d) (xs : List S) :
    n * xs.length ≤ d * sum u xs := by
  induction xs with
  | nil => simp [sum]
  | cons s ss ih =>
    rw [List.length_cons, Nat.mul_succ, sum, Nat.mul_add, Nat.add_comm]
    exact Nat.add_le_add (h s) ih

theorem floor_secures (C : Beliefs S) {u : Plan S} {n d : Nat}
    (h : floorAt u n d) : secure C u n d := fun xs _ => sum_lower h xs

def fixed (xs : List S) : Beliefs S := fun ys => ys = xs

theorem fixed_prior (xs : List S) (hne : xs ≠ []) (u v : Plan S) :
    Robust (fixed xs) u v ↔ sum v xs ≤ sum u xs := by
  have pos : 0 < xs.length := List.length_pos_iff.mpr hne
  constructor
  · intro h
    have g : secure (fixed xs) v (sum v xs) xs.length := by
      rintro _ rfl
      exact Nat.le_of_eq (Nat.mul_comm ..)
    have p := h _ _ pos g xs rfl
    rw [Nat.mul_comm] at p
    exact Nat.le_of_mul_le_mul_left p pos
  intro h n d _ g ys e
  change ys = xs at e
  subst ys
  exact Nat.le_trans (g xs rfl) (Nat.mul_le_mul_left d h)

theorem constant_sum (v : Nat) (xs : List S) : sum (fun _ => v) xs = v * xs.length := by
  induction xs with
  | nil => simp [sum]
  | cons t ts ih => simp [sum, ih, Nat.mul_succ, Nat.add_comm]

variable [DecidableEq S]

def outside (s : S) : Plan S := fun t => if t = s then 0 else 1

-- For every identity, the allowed lotteries can put arbitrarily little
-- probability anywhere else. The strict inequality excludes empty lists.
def Concentrates (C : Beliefs S) :=
  ∀ s k, ∃ xs, C xs ∧ k * sum (outside s) xs < xs.length

theorem point_masses (C : Beliefs S) (h : ∀ s, C [s]) : Concentrates C := by
  intro s k
  exact ⟨[s], h s, by simp [sum, outside]⟩

theorem sum_upper {u : Plan S} {b : Nat} (h : ∀ s, u s ≤ b) (s : S) (xs : List S) :
    sum u xs ≤ u s * xs.length + b * sum (outside s) xs := by
  induction xs with
  | nil => simp [sum]
  | cons t ts ih =>
    have e : u t ≤ u s + b * outside s t := by
      by_cases he : t = s
      · subst t; simp [outside]
      · simp [outside, he]; exact Nat.le_trans (h t) (Nat.le_add_left _ _)
    rw [sum, List.length_cons, Nat.mul_succ, sum, Nat.mul_add]
    omega

theorem security_is_floor {C : Beliefs S} (h : Concentrates C)
    {u : Plan S} (hb : bounded u) (n d : Nat) :
    secure C u n d ↔ floorAt u n d := by
  refine ⟨?_, floor_secures C⟩
  intro g s
  obtain ⟨b,lim⟩ := hb
  apply Classical.byContradiction
  intro fails
  have gap : d * u s + 1 ≤ n := by omega
  obtain ⟨xs,allowed,small⟩ := h s (d*b)
  have upper := Nat.mul_le_mul_left d (sum_upper lim s xs)
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc d b] at upper
  have lower := Nat.mul_le_mul_right xs.length gap
  rw [Nat.add_mul, Nat.one_mul] at lower
  have := g xs allowed
  omega

theorem robust_iff {C : Beliefs S} (h : Concentrates C)
    {u v : Plan S} (a : bounded u) (b : bounded v) :
    Robust C u v ↔ Maximin u v := by
  simp only [Robust, Maximin, security_is_floor h a, security_is_floor h b]

theorem scaled_outside (s : S) (k : Nat) (xs : List S) :
    sum (fun t => k * outside s t) xs = k * sum (outside s) xs := by
  induction xs with
  | nil => simp [sum]
  | cons t ts ih => simp [sum, ih, Nat.mul_add]

theorem exact_beliefs (C : Beliefs S) :
    (∀ u v : Plan S, bounded u → bounded v → (Robust C u v ↔ Maximin u v)) ↔
      Concentrates C := by
  refine ⟨?_, fun h _ _ a b => robust_iff h a b⟩
  intro agree s k
  apply Classical.byContradiction
  intro no
  let u : Plan S := fun t => k * outside s t
  let v : Plan S := fun _ => 1
  have hu : bounded u := by
    refine ⟨k, ?_⟩
    intro t
    simp only [u, outside]
    split <;> simp
  have hv : bounded v := ⟨1, fun _ => Nat.le_refl 1⟩
  have r : Robust C u v := by
    intro n d _ g xs allowed
    have bound : xs.length ≤ k * sum (outside s) xs :=
      Nat.le_of_not_gt (fun lt => no ⟨xs,allowed,lt⟩)
    have lower := g xs allowed
    unfold v at lower
    rw [constant_sum, Nat.one_mul] at lower
    unfold u
    rw [scaled_outside]
    exact Nat.le_trans lower (Nat.mul_le_mul_left d bound)
  have f := (agree u v hu hv).mp r 1 1 (by decide) (fun _ => by simp [v]) s
  simp [u, outside] at f

-- Two positions behind a veil. Both choice rules are invariant under
-- swapping the names. No individual is distinguished by the example.
def equalDraw : Beliefs Bool := fixed [false, true]
def unrestricted : Beliefs Bool := fun xs => xs ≠ []
def mixed : Beliefs Bool := fun xs => false ∈ xs ∧ true ∈ xs

theorem equal_means (u v : Plan Bool) :
    Robust equalDraw u v ↔ v false + v true ≤ u false + u true := by
  simpa [equalDraw, sum] using fixed_prior [false,true] (by decide) u v

theorem anonymous_mean (u v : Plan Bool) :
    Robust equalDraw u v ↔ Robust equalDraw (fun x => u (!x)) (fun x => v (!x)) := by
  rw [equal_means, equal_means]
  change _ ↔ v true + v false ≤ u true + u false
  omega

theorem anonymous_floor (u v : Plan Bool) :
    Maximin u v ↔ Maximin (fun x => u (!x)) (fun x => v (!x)) := by
  have swap (f : Plan Bool) (n d : Nat) :
      floorAt (fun x => f (!x)) n d ↔ floorAt f n d := by
    simp [floorAt, Bool.forall_bool, and_comm]
  simp only [Maximin, swap]

theorem all_lists : Concentrates unrestricted := point_masses _ (by simp [unrestricted])

theorem mixed_rich : Concentrates mixed := by
  intro s k
  let xs := (!s) :: List.replicate (k+1) s
  have zero (n : Nat) : sum (outside s) (List.replicate n s) = 0 := by
    induction n with
    | zero => simp [sum]
    | succ n ih => simp [List.replicate_succ, sum, ih, outside]
  refine ⟨xs, ?_, ?_⟩
  · cases s <;> simp [mixed, xs]
  · simp only [xs, sum, zero, Nat.add_zero, List.length_cons, List.length_replicate]
    cases s <;> simp [outside] <;> omega

theorem mixed_no_singleton (s : Bool) : ¬ mixed [s] := by cases s <;> simp [mixed]

def package (low high : Nat) : Plan Bool := fun x => if x then high else low

theorem crossing (floor low high : Nat) (serious : low < floor) (upside : floor ≤ high) :
    Maximin (package floor floor) (package low high) ∧
    ¬ Maximin (package low high) (package floor floor) ∧
    ((Robust equalDraw (package low high) (package floor floor) ∧
       ¬ Robust equalDraw (package floor floor) (package low high)) ↔
      2 * floor < low + high) := by
  have safe : Worst (package floor floor) false := by intro y; simp [package]
  have gamble : Worst (package low high) false := by
    intro y
    cases y <;> simp [package] <;> omega
  rw [minima safe gamble, minima gamble safe, equal_means, equal_means]
  simp only [package, Bool.false_eq_true, ↓reduceIte]
  omega

theorem two_institutions :
    Robust mixed (package 6 6) (package 1 15) ∧
    ¬ Robust mixed (package 1 15) (package 6 6) ∧
    Robust equalDraw (package 1 15) (package 6 6) ∧
    ¬ Robust equalDraw (package 6 6) (package 1 15) := by
  have a : bounded (package 6 6) := ⟨6, by intro i; cases i <;> decide⟩
  have b : bounded (package 1 15) := ⟨15, by intro i; cases i <;> decide⟩
  rw [robust_iff mixed_rich a b, robust_iff mixed_rich b a]
  obtain ⟨safe, risky, p⟩ := crossing 6 1 15 (by decide) (by decide)
  exact ⟨safe, risky, p.mpr (by decide)⟩

-- A limit for unbounded plans on infinitely many positions.
-- Any positive position may be certain. Alternatively take n tickets
-- marked 0 together with one ticket marked n+1.
def rare : Beliefs Nat := fun xs =>
  (∃ n, xs = [n+1]) ∨ ∃ n, xs = (n+1) :: List.replicate n 0

theorem repeated_zero (u : Plan Nat) (h : u 0 = 0) (n : Nat) :
    sum u (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, sum, ih, h]

theorem rare_rich : Concentrates rare := by
  intro s k
  cases s with
  | succ n => exact ⟨[n+1],.inl ⟨n,rfl⟩,by simp [sum,outside]⟩
  | zero =>
    refine ⟨(k+1) :: List.replicate k 0,.inr ⟨k,rfl⟩,?_⟩
    rw [sum, repeated_zero _ (by simp [outside])]
    simp [outside]

theorem unbounded_gap :
    Concentrates rare ∧ ¬ bounded (id : Plan Nat) ∧
    Robust rare id (fun _ => 1) ∧ Robust rare (fun _ => 1) id ∧
    ¬ Maximin (id : Plan Nat) (fun _ => 1) := by
  refine ⟨rare_rich,?_,?_,?_,?_⟩
  · rintro ⟨n,h⟩
    exact (Nat.not_succ_le_self n) (h (n+1))
  · intro a d _ secureOne xs ok
    have baseline := secureOne xs ok
    rw [constant_sum, Nat.one_mul] at baseline
    apply Nat.le_trans baseline
    apply Nat.mul_le_mul_left
    rcases ok with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · simp [sum]
    rw [sum, repeated_zero _ rfl]
    simp
  · intro a d _ secured
    have h : a ≤ d := by simpa [sum] using secured [1] (.inl ⟨0,rfl⟩)
    exact floor_secures rare (fun _ => by simpa using h)
  intro compare
  have h := compare 1 1 (by decide) (fun _ => by simp) 0
  simp at h

end Reconstruction

end Philosophy.Arguments.Maximin
end
