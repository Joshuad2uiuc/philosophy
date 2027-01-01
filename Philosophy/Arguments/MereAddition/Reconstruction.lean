module

public import Std

/-!
# Parfit — Mere addition and the repugnant conclusion

If each population change avoids making things worse, can two changes together leave a worse
population?
-/

@[expose] public section
namespace Philosophy.Arguments.MereAddition

namespace Reconstruction

variable {X : Type}

/-- The first argument is the worse outcome. -/
def Trans (w : X → X → Prop) : Prop := ∀ {x y z}, w x y → w y z → w x z

def Chains (w : X → X → Prop) : Prop :=
  ∀ {x y z}, ¬ w x y → ¬ w y z → ¬ w x z

/-- Parfit's local inference only uses transitivity of strict betterness. -/
theorem one_step {w : X → X → Prop} (tr : Trans w) {a plus b : X}
    (add : ¬ w plus a) (improve : w plus b) : ¬ w b a :=
  fun lose => add (tr improve lose)

/-- Uniformly strengthening this local inference to "better" costs exactly
    negative transitivity, the transitivity of not-worse. -/
theorem strengthening (w : X → X → Prop) :
    (∀ a plus b, ¬ w plus a → w plus b → w a b) ↔ Chains w := by
  constructor
  · intro h x y z first second last
    exact second (h y x z first last)
  · intro h a plus b first last
    exact Classical.byContradiction fun no => h first no last

/-- Two equal-size groups, or one undivided population. Welfare zero is
    neutral. In a mere addition the groups do not interact. -/
inductive Pop
  | uniform (number quality : Nat)
  | split (each high low : Nat)

open Pop

def A (n k : Nat) := uniform n (k+4)
def Plus (n k : Nat) := split n (k+4) 1
def Divided (n k : Nat) := split n (k+3) (k+3)
def B (n k : Nat) := uniform (n+n) (k+3)

/-- The lower group gains k+2 while the upper group loses one. -/
theorem distribution (k : Nat) :
    0 < 1 ∧ 1 < k+3 ∧ k+3 < k+4 ∧ k+4+1 < k+3+(k+3) := by omega

structure Rungs (w : Pop → Pop → Prop) : Prop where
  strict : Trans w
  added : ∀ n k, 0 < n → ¬ w (Plus n k) (A n k)
  equalized : ∀ n k, 0 < n → w (Plus n k) (Divided n k)
  regroup : ∀ n k p, w p (Divided n k) ↔ w p (B n k)

theorem local_paradox {w : Pop → Pop → Prop} (r : Rungs w) (n k : Nat) (pos : 0 < n) :
    ¬ w (B n k) (A n k) :=
  one_step (w := w) (a := A n k) (plus := Plus n k) (b := B n k) r.strict (r.added n k pos) ((r.regroup n k _).mp (r.equalized n k pos))

theorem better {w : Pop → Pop → Prop} (r : Rungs w) (chain : Chains w)
    (n k : Nat) (pos : 0 < n) : w (A n k) (B n k) :=
  (strengthening w).mpr chain _ _ _ (r.added n k pos)
    ((r.regroup n k _).mp (r.equalized n k pos))

/-- k+1 doublings ending at welfare 3. This is a uniform-population family. -/
theorem ladder {w : Pop → Pop → Prop} (r : Rungs w) (chain : Chains w)
    (n k : Nat) (pos : 0 < n) : w (A n k) (uniform (n * 2^(k+1)) 3) := by
  induction k generalizing n with
  | zero =>
    simpa [B, Nat.mul_two] using better r chain n 0 pos
  | succ k ih =>
    have down := ih (n+n) (by omega)
    have step := better r chain n (k+1) pos
    rw [show n * 2^(k+1+1) = (n+n) * 2^(k+1) by
          rw [Nat.pow_succ, Nat.mul_comm (2^(k+1)), ← Nat.mul_assoc, Nat.mul_two]]
    exact r.strict step down

def total : Pop → Nat
  | uniform n q => n*q
  | split n x y => n*x + n*y

def twiceMean : Pop → Nat
  | uniform _ q => q+q
  | split _ x y => x+y

def lower (score : Pop → Nat) (x y : Pop) : Prop := score x < score y

theorem score_chains (score : Pop → Nat) : Chains (lower score) := by
  intro x y z h g
  unfold lower at *
  omega

theorem total_rungs : Rungs (lower total) := by
  constructor
  · exact fun h g => Nat.lt_trans h g
  · intro n k _
    simp [lower, Plus, A, total]
  · intro n k hn
    have bound := Nat.mul_lt_mul_of_pos_left (distribution k).2.2.2 hn
    simpa only [lower, Plus, Divided, total, Nat.mul_add] using bound
  · intro n k p
    simp [lower, Divided, B, total, Nat.add_mul]

theorem average_blocks (n k : Nat) :
    lower twiceMean (Plus n k) (A n k) ∧
    lower twiceMean (Plus n k) (Divided n k) ∧
    lower twiceMean (B n k) (A n k) := by
  simp only [lower, A, Plus, Divided, B, twiceMean]
  omega

/-- Direct total-value route, independent of the ladder. The original profile
    can be heterogeneous. The bound on the new population is arbitrary. -/
theorem total_conclusion (original : List Nat) (floor epsilon : Nat) (positive : 0 < epsilon) :
    ∃ n, floor < n ∧ original.length < n ∧ original.sum < total (uniform n epsilon) := by
  let n := floor + original.length + original.sum + 1
  have bound := Nat.mul_le_mul_left n positive
  change n * 1 ≤ n * epsilon at bound
  rw [Nat.mul_one] at bound
  refine ⟨n, ?_, ?_, ?_⟩
  all_goals simp only [n, total] at *; omega

/-- Two assessments sometimes disagree about one step but agree over two.
    The coordinates are judgments, not population welfare levels. -/
def pair (q : Nat) : Nat × Nat :=
  if q % 2 = 0 then (q+4,q) else (q,q+4)

def assessment : Pop → Nat × Nat
  | uniform _ q => pair q
  | split _ x y =>
      if x = y then pair x
      else ((pair (x-1)).1 - 1, (pair (x-1)).2 - 1)

def rough (p q : Pop) : Prop :=
  (assessment p).1 < (assessment q).1 ∧ (assessment p).2 < (assessment q).2

theorem rough_irrefl (p : Pop) : ¬ rough p p := fun h => Nat.lt_irrefl _ h.1

theorem rough_rungs : Rungs rough := by
  constructor
  · exact fun h g => ⟨Nat.lt_trans h.1 g.1, Nat.lt_trans h.2 g.2⟩
  · intro n k _
    have ne : k + 4 ≠ 1 := by omega
    simp only [rough, Plus, A, assessment, ne, ↓reduceIte, pair]
    split <;> split <;> simp <;> omega
  · intro n k _
    have ne : k + 4 ≠ 1 := by omega
    simp only [rough, Plus, Divided, assessment, ne, ↓reduceIte, pair]
    split <;> split <;> simp <;> omega
  · intro n k p
    simp [rough, Divided, B, assessment]

theorem two_step_reversal (n k : Nat) (pos : 0 < n) :
    ¬ rough (B n (k+1)) (A n (k+1)) ∧
    ¬ rough (B (n+n) k) (B n (k+1)) ∧
    rough (B (n+n) k) (A n (k+1)) := by
  refine ⟨local_paradox rough_rungs n (k+1) pos,
    local_paradox rough_rungs (n+n) k (by omega), ?_⟩
  simp only [rough, A, B, assessment, pair]
  split <;> split <;> simp <;> omega

theorem rough_not_chains : ¬ Chains rough := by
  obtain ⟨x,y,z⟩ := two_step_reversal 1 0 (by decide)
  exact fun h => h y x z

end Reconstruction

end Philosophy.Arguments.MereAddition
end
