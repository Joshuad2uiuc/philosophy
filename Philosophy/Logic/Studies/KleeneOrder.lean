module

public import Philosophy.Logic.Studies.Degrees
public import Philosophy.Logic.Studies.Tolerance

/-!
# Kleene's logic of order

Marcos, Přenosil and Egré, SEP *Many-Valued Logic* §§2.2–2.3 and 2.5,
give the order test, the comparison with K3, LP and Belnap–Dunn logic,
and a problem about substitution under negation. Compare Přenosil,
*The lattice of super-Belnap logics*, p. 12, on the intersection and
the rule with an extra disjunct. We test the rule, without claiming
completeness of any axiomatization.

We reuse the constant-free bilateral language and one conclusion. Degrees
are doubled, so false, the middle and true have ranks 0, 1 and 2.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.KleeneOrder

open Philosophy.Logic.Bilateral
open Degrees (K3 rank k3_iff eval_k3)
open Tolerance (accepts)
open Tolerance.Standard (strict tolerant)

variable {α : Type} {Γ : Premises α} {p q : Formula α}

/-- Every lower bound of the premise degrees is a lower bound of the
conclusion's degree. This expresses the meet condition even for infinite
premise sets. The empty set admits the top rank as a lower bound. -/
def KO (Γ : Premises α) (p : Formula α) : Prop :=
  ∀ v : α → Evidence, Admissible K3 v → ∀ n : Nat, n ≤ 2 →
    (∀ r, Γ r → n ≤ rank (eval v r)) → n ≤ rank (eval v p)

/-- The two nonzero thresholds correspond to the two designation tests. -/
theorem thresholds {e : Evidence} (a : K3 e) :
    (2 ≤ rank e ↔ accepts strict e) ∧ (1 ≤ rank e ↔ accepts tolerant e) ∧
    rank e ≤ 2 := by
  rcases (k3_iff e).mp a with rfl | rfl | rfl <;> unfold accepts <;> decide

/-- At the upper threshold one must preserve truth. At the middle
threshold one must preserve nonfalsity. The LP equivalence uses the
verified exchange of gap and glut already established in Tolerance. -/
theorem intersection : KO Γ p ↔ Entails K3 Γ p ∧ Entails LP Γ p := by
  have tests (v : α → Evidence) (a : Admissible K3 v) (r : Formula α) :=
    thresholds (eval_k3 v r a)
  rw [← Tolerance.strict_k3, ← Tolerance.tolerant_lp]
  constructor
  · intro ko
    constructor
    · intro v a holds
      exact (tests v a.1 p).1.mp (ko v a.1 2 (by decide) fun r hr =>
        (tests v a.1 r).1.mpr (holds r hr))
    · intro v a holds
      exact (tests v a.1 p).2.1.mp (ko v a.1 1 (by decide) fun r hr =>
        (tests v a.1 r).2.1.mpr (holds r hr))
  · rintro ⟨upper, middle⟩ v a (_ | _ | _ | n) bound holds
    · exact Nat.zero_le _
    · exact (tests v a p).2.1.mpr (middle v ⟨a, trivial⟩ fun r hr =>
        (tests v a r).2.1.mp (holds r hr))
    · exact (tests v a p).1.mpr (upper v ⟨a, trivial⟩ fun r hr =>
        (tests v a r).1.mp (holds r hr))
    · omega

theorem of_fde (h : Entails FDE Γ p) : KO Γ p :=
  intersection.mpr ⟨h.restrict (fun _ _ => trivial), fde_to_lp h⟩

def only (p : Formula α) : Premises α := fun r => r = p

theorem single : KO (only p) q ↔
    ∀ v : α → Evidence, Admissible K3 v → rank (eval v p) ≤ rank (eval v q) := by
  constructor
  · intro ko v a
    exact ko v a _ (thresholds (eval_k3 v p a)).2.2 (by rintro _ rfl; exact Nat.le_refl _)
  · intro le v a n _ holds
    exact Nat.le_trans (holds p rfl) (le v a)

/-- Reversing a single-premise inference and negating both sides preserves
the order. In particular, mutual entailment survives negation. -/
theorem contrapose (h : KO (only p) q) : KO (only q.neg) p.neg := by
  refine single.mpr fun v a => ?_
  have hx := eval_k3 v p a
  have hy := eval_k3 v q a
  rw [eval, eval, (Degrees.strong_tables hy hx).1, (Degrees.strong_tables hx hy).1]
  exact Nat.sub_le_sub_left (single.mp h v a) _

def clash (x : Formula α) := x.conj x.neg
def eitherWay (x : Formula α) := x.disj x.neg

/-- The first rank is at most 1 and the second is at least 1. -/
theorem bounds (v : α → Evidence) (a : Admissible K3 v) (x : Formula α) :
    rank (eval v (clash x)) ≤ 1 ∧ 1 ≤ rank (eval v (eitherWay x)) := by
  unfold clash eitherWay
  simp only [eval]
  rcases (k3_iff _).mp (eval_k3 v x a) with e | e | e <;> rw [e] <;> decide

theorem from_clash (x y : Formula α) : KO (only (clash x)) (eitherWay y) :=
  single.mpr fun v a => Nat.le_trans (bounds v a x).1 (bounds v a y).2

/-- Přenosil's displayed rule carries an alternative r through the
inference. Taking a maximum with the same degree preserves an inequality. -/
theorem with_alternative (x y r : Formula α) :
    KO (only ((clash x).disj r)) ((eitherWay y).disj r) := by
  refine single.mpr fun v a => ?_
  have table (z : Formula α) :=
    (Degrees.strong_tables (eval_k3 v z a) (eval_k3 v r a)).2.2.1
  rw [eval, eval, table, table]
  have le := single.mp (from_clash x y) v a
  omega

/-- Removing the alternative on the right is safe precisely when that
alternative already supports the conclusion by itself. -/
theorem drop_iff (x y r : Formula α) :
    KO (only ((clash x).disj r)) (eitherWay y) ↔ KO (only r) (eitherWay y) := by
  rw [single, single]
  have table (v : α → Evidence) (a : Admissible K3 v) :
      rank (eval v ((clash x).disj r)) =
        max (rank (eval v (clash x))) (rank (eval v r)) :=
    (Degrees.strong_tables (eval_k3 v (clash x) a) (eval_k3 v r a)).2.2.1
  constructor
  · intro h v a
    have le := h v a
    rw [table v a] at le
    omega
  · intro h v a
    rw [table v a]
    have alt := h v a
    have le := single.mp (from_clash x y) v a
    omega

namespace Examples

abbrev smoke : Formula Nat := .atom 0
abbrev alarm : Formula Nat := .atom 1
abbrev drill : Formula Nat := .atom 2

/-- The atom with the specified index is open. All others have the
same Boolean setting. -/
def openAt (i : Nat) (b : Bool) (j : Nat) : Evidence :=
  if j = i then .gap else .ofBool b

theorem allowed (i : Nat) (b : Bool) : Admissible K3 (openAt i b) := by
  intro j
  unfold openAt
  split
  · exact (k3_iff _).mpr (.inr (.inl rfl))
  · cases b
    · exact (k3_iff _).mpr (.inl rfl)
    · exact (k3_iff _).mpr (.inr (.inr rfl))

/-- Neither arbitrary conclusions from a contradiction nor excluded
middle without premises are valid. Combining them gives a KO rule
that fails in FDE, where gaps can coexist with gluts. -/
theorem split :
    KO (only (clash smoke)) (eitherWay alarm) ∧
    ¬ KO (only (clash smoke)) alarm ∧
    ¬ KO (fun _ => False) (eitherWay alarm) ∧
    ¬ Entails FDE (only (clash smoke)) (eitherWay alarm) := by
  refine ⟨from_clash _ _, ?_, ?_, ?_⟩
  · intro h
    exact (show ¬ 1 ≤ 0 by decide) (single.mp h _ (allowed 0 false))
  · intro h
    exact (show ¬ 2 ≤ 1 by decide) (h _ (allowed 1 true) 2 (by decide) fun _ f => f.elim)
  · intro h
    let v := fun i : Nat => if i = 0 then Evidence.glut else Evidence.gap
    exact Bool.false_ne_true (h v ⟨fun _ => trivial, by rintro _ rfl; rfl⟩)

/-- A definite drill can outrank an open alarm. Replacing the drill
alternative with the alarm itself licenses dropping the repeated term. -/
theorem fallback :
    KO (only ((clash smoke).disj drill)) ((eitherWay alarm).disj drill) ∧
    ¬ KO (only ((clash smoke).disj drill)) (eitherWay alarm) ∧
    KO (only ((clash smoke).disj alarm)) (eitherWay alarm) := by
  refine ⟨with_alternative _ _ _, ?_, (drop_iff ..).mpr ?_⟩
  · intro h
    exact (show ¬ 2 ≤ 1 by decide) (single.mp ((drop_iff ..).mp h) _ (allowed 1 true))
  · refine single.mpr fun v a => ?_
    change rank (eval v alarm) ≤ rank ((eval v alarm).disj (eval v alarm.neg))
    rw [(Degrees.strong_tables (eval_k3 v alarm a) (eval_k3 v alarm.neg a)).2.2.1]
    exact Nat.le_max_left _ _

/-- Two LP theorems entail each other. Their negations need not.
KO already distinguishes the original formulas by their degrees. -/
theorem under_negation :
    let x := eitherWay smoke
    let y := eitherWay alarm
    Entails LP (only x) y ∧ Entails LP (only y) x ∧
    ¬ Entails LP (only x.neg) y.neg ∧ ¬ KO (only y) x := by
  intro x y
  refine ⟨fun v m => valid_iff.mp (lp_excluded_middle alarm) v m.admissible,
    fun v m => valid_iff.mp (lp_excluded_middle smoke) v m.admissible, ?_, ?_⟩
  · intro h
    let v := fun i : Nat => if i = 0 then Evidence.glut else Evidence.trueOnly
    have a : Admissible LP v := by
      intro i
      left
      unfold v
      split <;> rfl
    exact Bool.false_ne_true (h v ⟨a, by rintro _ rfl; rfl⟩)
  · intro h
    exact (show ¬ 2 ≤ 1 by decide) (single.mp h _ (allowed 0 true))

end Examples
end Philosophy.Logic.Studies.KleeneOrder
end
