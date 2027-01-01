module

public import Std
public import Philosophy.Logic.Bilateral.Examples

/-!
# What does an intermediate value license?

* João Marcos, Adam Přenosil and Paul Egré, SEP, “Many-Valued Logic”,
  §§2.2–2.3. Strong Kleene K3 uses truth alone as the designated value.
  We give the single-conclusion, constant-free fragment using the same
  evaluator as LP and FDE. Compare Adam Přenosil,
  *The lattice of super-Belnap logics* (2021 preprint), Fig. 1, p. 11.
* Petr Cintula, Christian G. Fermüller and Carles Noguera, SEP, “Fuzzy
  Logic”, §§1–2, 10. Compare Petr Hájek, *Metamathematics of Fuzzy Logic*
  (1998), §2.1, especially Theorem 2.1.8. We restrict three standard
  t-norms and their residual implications to rational grades.

The cases are our illustrations. The second part proves laws of operations
on degrees directly. It gives no completeness result for a proof system or
for real-valued semantics. Grades express degrees of truth here.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Degrees

open Philosophy.Logic.Bilateral

/-- FDE permits both gaps and gluts. K3 excludes gluts, LP excludes gaps. -/
abbrev K3 := Evidence.Consistent

universe u
variable {α : Type u}

theorem k3_iff (e : Evidence) :
    K3 e ↔ e = .falseOnly ∨ e = .gap ∨ e = .trueOnly := by
  rcases e with ⟨p, n⟩
  cases p <;> cases n <;> simp [K3, Evidence.Consistent, Evidence.falseOnly,
    Evidence.gap, Evidence.trueOnly]

/-- Scale 0, 1/2, 1 by two to check the strong Kleene tables using
natural numbers. Only the restriction to K3 is used here. -/
def rank (e : Evidence) : Nat :=
  if e.positive then 2 else if e.negative then 0 else 1

theorem strong_tables {x y : Evidence} (hx : K3 x) (hy : K3 y) :
    rank x.neg = 2 - rank x ∧ rank (x.conj y) = min (rank x) (rank y) ∧
    rank (x.disj y) = max (rank x) (rank y) ∧ (x.positive = true ↔ rank x = 2) := by
  rcases (k3_iff x).mp hx with rfl | rfl | rfl <;>
    rcases (k3_iff y).mp hy with rfl | rfl | rfl <;> decide

theorem eval_k3 (v : α → Evidence) (p : Formula α) (h : Admissible K3 v) :
    K3 (eval v p) := by
  induction p with
  | atom a => exact h a
  | neg a ha => exact fun e => ha e.symm
  | conj a b ha hb =>
    simp only [eval, K3, Evidence.Consistent, Evidence.conj,
      Bool.and_eq_true, Bool.or_eq_true] at *
    grind
  | disj a b ha hb =>
    simp only [eval, K3, Evidence.Consistent, Evidence.disj,
      Bool.and_eq_true, Bool.or_eq_true] at *
    grind

theorem k3_detach (p q : Formula α) :
    Entails K3 (pair p (p.material q)) q := by
  intro v m
  obtain ⟨h, a, b⟩ := models_pair_iff.mp m
  exact detach_of_consistent (eval_k3 v p h) a b

namespace Partial

/-- A partial test on a record has no result. A separate query asks whether
the record is in the index. The conjunction models a logical filter. -/
abbrev passes : Formula Bool := .atom false
abbrev indexed : Formula Bool := .atom true

def reading (present : Bool) : Bool → Evidence
  | false => .gap
  | true => .ofBool present

theorem allowed (present : Bool) : Admissible K3 (reading present) := by
  intro a
  cases a <;> cases present <;> simp [reading, K3, Evidence.Consistent,
    Evidence.gap, Evidence.ofBool]

/-- The index can settle rejection while the partial test remains open. -/
theorem filter :
    eval (reading false) (indexed.conj passes) = .falseOnly ∧
    eval (reading true) (indexed.conj passes) = .gap ∧
    ¬Valid K3 (passes.disj passes.neg) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  exact Bool.false_ne_true (valid_iff.mp h _ (allowed true))

end Partial

namespace Alarm

abbrev smoke : Formula Bool := .atom false
abbrev siren : Formula Bool := .atom true
abbrev reports := pair smoke (smoke.material siren)

/-- The reports say “smoke” and “no smoke or siren”. The inference has
a K3 model. A contradictory smoke report and a silent siren defeat it
as soon as we admit the LP assignment, also available in FDE. -/
theorem siren_required :
    Satisfiable K3 reports ∧ Entails K3 reports siren ∧
    ¬Entails LP reports siren ∧ ¬Entails FDE reports siren := by
  refine ⟨⟨fun _ => .trueOnly, models_pair_iff.mpr ⟨?_, rfl, rfl⟩⟩,
    k3_detach smoke siren, not_lp_material_detachment,
    not_fde_material_detachment⟩
  intro _
  simp [K3, Evidence.Consistent, Evidence.trueOnly]

end Alarm

namespace Fuzzy

abbrev Grade := {x : Rat // 0 ≤ x ∧ x ≤ 1}

inductive Family where
  | lukasiewicz
  | godel
  | product
  deriving DecidableEq, Repr

open Family

def top : Grade := ⟨1, by grind⟩
def half : Grade := ⟨1/2, by grind⟩
def high : Grade := ⟨3/4, by grind⟩

/-- Strong conjunction. Gödel conjunction is also the weak minimum. -/
def strong (f : Family) (x y : Grade) : Grade :=
  match f with
  | lukasiewicz => ⟨if x.val + y.val ≤ 1 then 0 else x.val + y.val - 1, by
      have := x.property
      have := y.property
      split <;> grind⟩
  | godel => if x.val ≤ y.val then x else y
  | product => ⟨x.val * y.val, Rat.mul_nonneg x.property.1 y.property.1, by
      have h := Rat.mul_le_mul_of_nonneg_left y.property.2 x.property.1
      rw [Rat.mul_one] at h
      exact Rat.le_trans h x.property.2⟩

/-- The quotient branch requires a strictly positive antecedent. -/
def implies (f : Family) (x z : Grade) : Grade :=
  if h : x.val ≤ z.val then top else
    match f with
    | lukasiewicz => ⟨1 - x.val + z.val, by
        have := x.property
        have := z.property
        grind⟩
    | godel => z
    | product => ⟨z.val / x.val, by
        have hz := z.property.1
        have hx : 0 < x.val := by grind
        have a := (Rat.div_lt_iff (a := z.val) (c := 0) hx)
        have b := (Rat.div_lt_iff (a := z.val) (c := 1) hx)
        rw [Rat.zero_mul] at a
        rw [Rat.one_mul] at b
        grind⟩

/-- The residual is the greatest permissible second input to a strong
conjunction with upper bound z. -/
theorem residuation (f : Family) (x y z : Grade) :
    (strong f x y).val ≤ z.val ↔ y.val ≤ (implies f x z).val := by
  have hx := x.property
  have hy := y.property
  have hz := z.property
  cases f with
  | lukasiewicz | godel =>
    simp only [strong, implies, top]
    split <;> split <;> grind
  | product =>
    simp only [strong, implies]
    split
    · have h := Rat.mul_le_mul_of_nonneg_left hy.2 hx.1
      rw [Rat.mul_one] at h
      simp only [top]
      grind
    · have pos : 0 < x.val := by grind
      rw [← Rat.not_lt, ← Rat.not_lt, Rat.div_lt_iff' pos]

/-- Graded detachment. A lower bound on a rule gives a lower bound on
its conclusion once combined with the actual antecedent. -/
theorem detach (f : Family) (x y z : Grade) (h : y.val ≤ (implies f x z).val) :
    (strong f x y).val ≤ z.val := (residuation f x y z).mpr h

/-- A half-grade antecedent and an undefined test both occupy a middle
place. For the latter the material self-conditional is still undefined.
For the former every residual self-conditional has degree one. -/
theorem self_conditionals :
    eval (Partial.reading true) (Partial.passes.material Partial.passes) = .gap ∧
    ∀ f x, implies f x x = top := by
  refine ⟨rfl, fun f x => ?_⟩
  simp [implies]

/-- A rubric counts “clear” twice. Only the minimum preserves every
score under repetition. At three quarters all three answers differ. -/
theorem double_count :
    (∀ x, strong godel x x = x) ∧
    strong lukasiewicz high high = half ∧
    strong godel high high = high ∧
    (strong product high high).val = 9/16 := by
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · simp [strong]
  · apply Subtype.ext
    simp only [strong, high, half]
    grind
  · simp [strong]
  · simp only [strong, high]
    grind

/-- “Warm” scores 3/4. For “warm implies comfortable” to score at least
3/4, these are the *exact* lower bounds on “comfortable”. -/
theorem comfort (z : Grade) :
    (high.val ≤ (implies lukasiewicz high z).val ↔ 1/2 ≤ z.val) ∧
    (high.val ≤ (implies godel high z).val ↔ 3/4 ≤ z.val) ∧
    (high.val ≤ (implies product high z).val ↔ 9/16 ≤ z.val) := by
  rw [← residuation, ← residuation, ← residuation]
  rw [double_count.2.1, double_count.2.2.1, double_count.2.2.2]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Start at full height membership and remove the guarantee lost at
each comparison with a slightly shorter person. -/
def floorAfter (f : Family) (tolerance : Grade) : Nat → Grade
  | 0 => top
  | n+1 => strong f (floorAfter f tolerance n) tolerance

theorem strong_mono (f : Family) {x y : Grade} (h : x.val ≤ y.val) (z : Grade) :
    (strong f x z).val ≤ (strong f y z).val := by
  cases f with
  | lukasiewicz | godel =>
    simp only [strong]
    split <;> split <;> grind
  | product => exact Rat.mul_le_mul_of_nonneg_right h z.property.1

theorem chain_bound (f : Family) (t : Grade) (scores : Nat → Grade)
    (start : scores 0 = top)
    (steps : ∀ i, t.val ≤ (implies f (scores i) (scores (i+1))).val) (n : Nat) :
    (floorAfter f t n).val ≤ (scores n).val := by
  induction n with
  | zero =>
    rw [start, floorAfter]
    exact Rat.le_refl
  | succ n ih =>
    exact Rat.le_trans (strong_mono f ih t)
      (detach f (scores n) t (scores (n+1)) (steps n))

/-- The bound can actually occur throughout a single chain. -/
theorem tight (f : Family) (t : Grade) (i : Nat) :
    t.val ≤ (implies f (floorAfter f t i) (floorAfter f t (i+1))).val :=
  (residuation ..).mp Rat.le_refl

/-- A scaled-down sorites with tolerance 3/4. Even when every local
implication reaches the threshold, the final grade can reach zero in
the Łukasiewicz case. The two other four-step guarantees stay positive. -/
theorem four_steps :
    (floorAfter lukasiewicz high 4).val = 0 ∧
    (floorAfter godel high 4).val = 3/4 ∧
    (floorAfter product high 4).val = 81/256 := by
  simp only [floorAfter, strong, top, high]
  grind

end Fuzzy

end Philosophy.Logic.Studies.Degrees
end
