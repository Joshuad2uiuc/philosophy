module

public import Init

/-!
# A common propositional language for FDE, LP and classical logic

An assignment gives each atom independent positive and negative truth components.
Negation exchanges them. Conjunction needs both positive components but only
one negative component. Disjunction is dual. These clauses stay fixed when we
restrict assignments. The metatheory uses Lean propositions and equality.

This fragment has no constants, quantifiers or truth predicate. The only
conditional defined here is the material abbreviation.

For the truth conditions see Priest, *The Logic of Paradox* (1979), §§III–IV,
and *Logic of Paradox Revisited* (1984), §1. For FDE see Shramko, *First-Degree
Entailment and Binary Consequence Systems* (2020), §1. We represent membership
of truth and falsity in a semantic value by two Booleans.
-/

@[expose] public section
namespace Philosophy.Logic.Bilateral

universe u

/-- The two bits record support for truth and support for falsity. -/
structure Evidence where
  positive : Bool
  negative : Bool
  deriving DecidableEq, Repr

namespace Evidence

def trueOnly : Evidence := ⟨true, false⟩
def falseOnly : Evidence := ⟨false, true⟩
def glut : Evidence := ⟨true, true⟩
def gap : Evidence := ⟨false, false⟩

def neg (e : Evidence) : Evidence := ⟨e.negative, e.positive⟩

def conj (e f : Evidence) : Evidence :=
  ⟨e.positive && f.positive, e.negative || f.negative⟩

def disj (e f : Evidence) : Evidence :=
  ⟨e.positive || f.positive, e.negative && f.negative⟩

/-- A local consistency condition can hold even if other formulas are gluts. -/
def Consistent (e : Evidence) : Prop := ¬(e.positive = true ∧ e.negative = true)

def ofBool (b : Bool) : Evidence := ⟨b, !b⟩

@[simp] theorem neg_neg (e : Evidence) : e.neg.neg = e := rfl

theorem neg_conj (e f : Evidence) : (e.conj f).neg = e.neg.disj f.neg := rfl

theorem neg_disj (e f : Evidence) : (e.disj f).neg = e.neg.conj f.neg := rfl

end Evidence

/-- FDE allows all four values. -/
def FDE (_ : Evidence) : Prop := True

/-- Priest's LP admits a glut but excludes a gap. -/
def LP (e : Evidence) : Prop := e.positive = true ∨ e.negative = true

/-- The classical restriction admits exactly one component. -/
def Bivalent (e : Evidence) : Prop := e.negative = !e.positive

theorem bivalent_iff (e : Evidence) : Bivalent e ↔ LP e ∧ e.Consistent := by
  rcases e with ⟨p, n⟩
  cases p <;> cases n <;> simp [Bivalent, LP, Evidence.Consistent]

/-- Atoms may belong to any type. -/
inductive Formula (α : Type u) where
  | atom (a : α)
  | neg (p : Formula α)
  | conj (p q : Formula α)
  | disj (p q : Formula α)
  deriving DecidableEq, Repr

variable {α : Type u}

/-- Material implication is disjunction with the negated antecedent. -/
def Formula.material (p q : Formula α) : Formula α := .disj (.neg p) q

/-- Assignment restrictions apply at atoms. -/
def Admissible (D : Evidence → Prop) (v : α → Evidence) : Prop := ∀ a, D (v a)

def eval (v : α → Evidence) : Formula α → Evidence
  | .atom a => v a
  | .neg p => (eval v p).neg
  | .conj p q => (eval v p).conj (eval v q)
  | .disj p q => (eval v p).disj (eval v q)

/-- Positive designation does not require absence of negative support. -/
def Holds (v : α → Evidence) (p : Formula α) : Prop := (eval v p).positive = true

variable (v : α → Evidence) (p q : Formula α)

@[simp] theorem holds_atom (a : α) : Holds v (.atom a) ↔ (v a).positive = true := Iff.rfl

@[simp] theorem holds_neg : Holds v (.neg p) ↔ (eval v p).negative = true := Iff.rfl

@[simp] theorem holds_conj :
    Holds v (.conj p q) ↔ Holds v p ∧ Holds v q := by
  simp [Holds, eval, Evidence.conj]

@[simp] theorem holds_disj :
    Holds v (.disj p q) ↔ Holds v p ∨ Holds v q := by
  simp [Holds, eval, Evidence.disj]

theorem holds_material :
    Holds v (p.material q) ↔ Holds v p.neg ∨ Holds v q :=
  holds_disj v p.neg q

theorem de_morgan_conj :
    eval v (.neg (.conj p q)) = eval v (.disj p.neg q.neg) := rfl

theorem de_morgan_disj :
    eval v (.neg (.disj p q)) = eval v (.conj p.neg q.neg) := rfl

/-- No compound formula has a gap under an LP assignment. -/
theorem eval_lp (h : Admissible LP v) : LP (eval v p) := by
  induction p with
  | atom a => exact h a
  | neg a ih => exact Or.symm ih
  | conj a b ha hb =>
    rcases ha with ta | fa
    · rcases hb with tb | fb
      · exact .inl ((holds_conj v a b).mpr ⟨ta, tb⟩)
      · exact .inr ((holds_disj v a.neg b.neg).mpr (.inr fb))
    · exact .inr ((holds_disj v a.neg b.neg).mpr (.inl fa))
  | disj a b ha hb =>
    rcases ha with ta | fa
    · exact .inl ((holds_disj v a b).mpr (.inl ta))
    · rcases hb with tb | fb
      · exact .inl ((holds_disj v a b).mpr (.inr tb))
      · exact .inr ((holds_conj v a.neg b.neg).mpr ⟨fa, fb⟩)

/-- Ordinary two-valued evaluation in exactly the same syntax. -/
def boolean (b : α → Bool) : Formula α → Bool
  | .atom a => b a
  | .neg a => !boolean b a
  | .conj a c => boolean b a && boolean b c
  | .disj a c => boolean b a || boolean b c

/-- The Boolean embedding preserves both components of every formula. -/
theorem eval_of_bool (b : α → Bool) :
    eval (Evidence.ofBool ∘ b) p = Evidence.ofBool (boolean b p) := by
  induction p with
  | atom => rfl
  | neg a ih => simp [eval, boolean, ih, Evidence.ofBool, Evidence.neg]
  | conj a c ha hc => simp [eval, boolean, ha, hc, Evidence.ofBool, Evidence.conj]
  | disj a c ha hc => simp [eval, boolean, ha, hc, Evidence.ofBool, Evidence.disj]

theorem bivalent_assignment (h : Admissible Bivalent v) :
    v = Evidence.ofBool ∘ (Evidence.positive ∘ v) := by
  funext a
  change v a = ⟨(v a).positive, !(v a).positive⟩
  rw [← show (v a).negative = !(v a).positive from h a]

theorem eval_bivalent (h : Admissible Bivalent v) : Bivalent (eval v p) := by
  rw [bivalent_assignment v h, eval_of_bool]
  rfl

end Philosophy.Logic.Bilateral
end
