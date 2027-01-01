module

public import Philosophy.Logic.Bilateral.Consequence

/-!
# What can a truth function do?

We use the Boolean interpretation of the library's propositional formulas.
The atom type can vary. Material implication is defined from negation and
disjunction. Consequence quantifies over all assignments.

Curtis Franks, SEP *Propositional Logic*, opening example and §§2.1.2,
2.1.4, motivates the Socrates test and the material conditional. We translate
to NAND, crediting Peirce and Sheffer through Franks.
Lloyd Humberstone, SEP
*Sentence Connectives in Formal Logic*, §§4.3–4.4, asks about iterated
negation and logical subtraction. The two-bit construction and the
forgetting test below are our semantic reconstructions.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Propositions

open Philosophy.Logic.Bilateral
open Formula

universe u
variable {α : Type u} {Γ : Premises α} {p q : Formula α}

/-! ## Classical propositional consequence -/

/-- The condition holds at all models of Γ exactly when adding the antecedent
to Γ suffices for the consequent. -/
theorem material_deduction :
    BooleanEntails Γ (material p q) ↔ BooleanEntails (fun a => a = p ∨ Γ a) q := by
  have table (b : α → Bool) :
      boolean b (material p q) = true ↔ (boolean b p = true → boolean b q = true) := by
    change (!boolean b p || boolean b q) = true ↔ _
    cases boolean b p <;> cases boolean b q <;> decide
  constructor
  · intro h b assumptions
    exact (table b).mp (h b fun a ha => assumptions a (.inr ha)) (assumptions p (.inl rfl))
  · intro h b assumptions
    apply (table b).mpr
    intro hp
    apply h b
    rintro a (rfl | ha)
    · exact hp
    · exact assumptions _ ha

/-- One true row, even a row where both statements hold, does not establish
that the consequent follows from the antecedent. -/
theorem one_row :
    boolean (fun _ => true) (material (atom false) (atom true)) = true ∧
    ¬BooleanEntails (fun a => a = atom false) (atom true) := by
  refine ⟨rfl, fun h => Bool.noConfusion (h Bool.not ?_)⟩
  rintro _ rfl
  rfl

/-- Even on a fixed assignment, no binary truth function can test
entailment from the current values of two formulas. Compare p, p with
p, q when p and q are distinct letters that both happen to hold. -/
theorem no_row_test :
    ¬∃ test : Bool → Bool → Bool, ∀ p q : Formula Bool,
      test (boolean (fun _ => true) p) (boolean (fun _ => true) q) = true ↔
        BooleanEntails (fun a => a = p) q := by
  rintro ⟨test, h⟩
  have yes : test true true = true :=
    (h (atom false) (atom false)).mpr (fun _ hb => hb _ rfl)
  exact one_row.2 ((h (atom false) (atom true)).mp yes)

/-- Three sentence letters. The first one is opaque to the Boolean evaluator. -/
inductive Letter where
  | all_mortal
  | socrates_human
  | socrates_mortal

open Letter

/-- A conjunction yields its first conjunct. Reaching the third letter
requires more. We supply the Socrates instance explicitly as a bridge. -/
theorem socrates :
    let premise := conj (atom all_mortal) (atom socrates_human)
    let instance_rule := material (atom all_mortal)
      (material (atom socrates_human) (atom socrates_mortal))
    BooleanEntails (fun a => a = premise) (atom all_mortal) ∧
    ¬BooleanEntails (fun a => a = premise) (atom socrates_mortal) ∧
    BooleanEntails (fun a => a = premise ∨ a = instance_rule) (atom socrates_mortal) := by
  intro premise instance_rule
  refine ⟨?_, ?_, ?_⟩
  · intro b h
    exact (Bool.and_eq_true_iff.mp (h premise rfl)).1
  · let b : Letter → Bool
      | socrates_mortal => false
      | _ => true
    intro h
    have bad : false = true := h b (by
      rintro _ rfl
      rfl)
    contradiction
  · intro b h
    obtain ⟨major, minor⟩ := Bool.and_eq_true_iff.mp (h premise (.inl rfl))
    have rule := h instance_rule (.inr rfl)
    change (!b all_mortal || (!b socrates_human || b socrates_mortal)) = true at rule
    change b all_mortal = true at major
    change b socrates_human = true at minor
    rw [major, minor] at rule
    exact rule

/-! ## Replacing every connective by NAND -/

inductive Stroke (α : Type u) where
  | input (a : α)
  | nand (x y : Stroke α)

def run (b : α → Bool) : Stroke α → Bool
  | .input a => b a
  | .nand x y => !(run b x && run b y)

def invert (x : Stroke α) : Stroke α := .nand x x

def compile : Formula α → Stroke α
  | .atom a => .input a
  | .neg x => invert (compile x)
  | .conj x y => invert (.nand (compile x) (compile y))
  | .disj x y => .nand (invert (compile x)) (invert (compile y))

/-- The translation preserves every row, including for nested formulas. -/
theorem compile_correct (b : α → Bool) (f : Formula α) :
    run b (compile f) = boolean b f := by
  induction f with
  | atom => rfl
  | neg x ih =>
    simp only [compile, invert, run, ih, boolean]
    cases boolean b x <;> rfl
  | conj x y ih jh | disj x y ih jh =>
    simp only [compile, invert, run, ih, jh, boolean]
    cases boolean b x <;> cases boolean b y <;> rfl

/-! ## Can a connective applied twice give classical negation? -/

/-- The two coordinates are separate Boolean evaluations. Designation reads
the first. A single step can depend on information hidden in the second. -/
def turn (v : Bool × Bool) : Bool × Bool := (v.2, !v.1)

/-- On two values, inspect the orbit of false. On four, a quarter turn
squares to coordinatewise complementation. -/
theorem demi_negation :
    (¬∃ f : Bool → Bool, ∀ x, f (f x) = !x) ∧
    (∀ v, turn (turn v) = (!v.1, !v.2)) ∧
    (¬∃ g : Bool → Bool, ∀ v, (turn v).1 = g v.1) := by
  refine ⟨?_, fun _ => rfl, ?_⟩
  · rintro ⟨f, d⟩
    have a := d false
    have b := d true
    cases e : f false with
    | false =>
      rw [e, e] at a
      contradiction
    | true =>
      rw [e] at a
      change f true = true at a
      rw [a, a] at b
      contradiction
  · rintro ⟨g, h⟩
    exact Bool.noConfusion ((h (false, false)).trans (h (false, true)).symm)

/-! ## Can we subtract Sunday's rain from the weekend report? -/

/-- Hudson's proposal as reported by Humberstone gives a conditional.
It is the weakest sufficient extra premise, by material deduction.
It recovers Saturday on rows where Sunday holds, but may be true even
when both days are dry. No binary truth function cancels conjunction. -/
theorem rain_subtraction :
    (∀ (sat sun : Formula Bool) (Γ : Premises Bool),
      BooleanEntails Γ (material sun (conj sat sun)) ↔
        BooleanEntails (fun a => a = sun ∨ Γ a) (conj sat sun)) ∧
    (∀ sat sun : Bool, (!sun || (sat && sun)) = (!sun || sat)) ∧
    ((!false || (false && false)) = true) ∧
    ¬∃ remove : Bool → Bool → Bool, ∀ sat sun, remove (sat && sun) sun = sat := by
  refine ⟨fun _ _ _ => material_deduction, ?_, rfl, ?_⟩
  · intro sat sun
    cases sat <;> cases sun <;> rfl
  · rintro ⟨remove, h⟩
    exact Bool.noConfusion ((h false false).symm.trans (h true false))

/-- Our alternative changes the operation. Forget the value of one named
atom by allowing either answer. The distinguished atom is indexed by none. -/
def vary (b : α → Bool) (x : Bool) : Option α → Bool
  | none => x
  | some a => b a

def forget (f : Formula (Option α)) (b : α → Bool) : Bool :=
  boolean (vary b false) f || boolean (vary b true) f

/-- Forgetting Sunday from a conjunction recovers its other conjunct on
every assignment exactly when that conjunct is independent of Sunday. -/
theorem recover_report (f : Formula (Option α)) :
    (∀ b x, forget (conj f (atom none)) b = boolean (vary b x) f) ↔
    (∀ b, boolean (vary b false) f = boolean (vary b true) f) := by
  have keep (b : α → Bool) :
      forget (conj f (atom none)) b = boolean (vary b true) f := by
    change ((boolean (vary b false) f && false) || (boolean (vary b true) f && true)) = _
    cases boolean (vary b false) f <;> cases boolean (vary b true) f <;> rfl
  constructor
  · exact fun h b => (h b false).symm.trans (keep b)
  · intro h b x
    cases x
    · exact (keep b).trans (h b).symm
    · exact keep b

end Philosophy.Logic.Studies.Propositions
