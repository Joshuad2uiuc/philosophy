module

public import Philosophy.Connections.Liar

/-!
# Three uses of Priest's Logic of Paradox

In the bilateral semantics a sentence is designated when it has positive support.
It may also have negative support. Negation exchanges the two components
(Priest, *The Logic of Paradox*, 1979, §§III–IV).

We use the repository's Liar graph and its translation into LP. The concrete
assignments, the single membership clause and the parcel story are worked
reconstructions. Graph equations and restrictions on evidence are Lean claims.
Negation inside a formula is always `Formula.neg`.
-/

@[expose] public section
namespace Philosophy.Examples.Paradox

open Philosophy.Logic.Bilateral

/-!
## The Liar and an external test for absence

In `dialogue`, name `true` says that its own truth claim is false. Name `false`
simply affirms itself. The two names are separate from the Boolean base facts.
Transparency equates each name's whole value with the value of its body.
Compare `Reconstruction.revenge` for the general absence challenge.
-/
namespace Liar

open Philosophy.Arguments.Liar.Reconstruction (dialogue)
open Philosophy.Connections.Liar (Solution flatten liar_value)

abbrev sentence : Formula (Bool ⊕ Bool) := flatten (.truth true)
abbrev teller : Formula (Bool ⊕ Bool) := flatten (.truth false)

/-- Transparency equates the signs of the Liar. LP excludes their joint absence. -/
theorem both_signs {ρ : Bool ⊕ Bool → Evidence} (s : Solution id dialogue ρ) :
    Holds ρ sentence ∧ Holds ρ sentence.neg := by
  have e := liar_value id dialogue s (i := true) rfl
  change (ρ (.inr true)).positive = true ∧ (ρ (.inr true)).negative = true
  rw [e]
  exact ⟨rfl, rfl⟩

def assignment : Bool ⊕ Bool → Evidence
  | .inl b => .ofBool b
  | .inr true => .glut
  | .inr false => .falseOnly

/-- An actual solution makes both signs available while the teller remains undesignated. -/
theorem nontrivial :
    Solution id dialogue assignment ∧ Holds assignment sentence ∧
      Holds assignment sentence.neg ∧ ¬Holds assignment teller := by
  have s : Solution id dialogue assignment := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro i
      cases i <;> rfl
    · rintro (b | b) <;> cases b
      · exact .inr rfl
      · exact .inl rfl
      · exact .inr rfl
      · exact .inl rfl
  exact ⟨s, (both_signs s).1, (both_signs s).2, Bool.false_ne_true⟩

/-- A Boolean report in the metalanguage. It tests the positive bit alone. -/
def absence (e : Evidence) : Evidence := .ofBool (!e.positive)

/-- Reading “this sentence is undesignated” as this report would require
a Boolean equal to its complement, even if we dropped the LP restriction. -/
theorem no_absence_fixed_point : ¬ ∃ e, e = absence e := by
  rintro ⟨⟨p, n⟩, h⟩
  have k := congrArg Evidence.positive h
  cases p <;> contradiction

/-- Even just matching the positive bit of the report uniformly is impossible
in the constant-free unary language. Every formula preserves the all-glut input. -/
theorem absence_undefinable :
    ¬ ∃ p : Formula Unit, ∀ e, LP e →
      (eval (fun _ => e) p).positive = (absence e).positive := by
  rintro ⟨p, h⟩
  have k := h .glut (.inl rfl)
  rw [eval_fixed .glut rfl] at k
  exact Bool.false_ne_true k.symm

end Liar

/-!
## Russell's diagonal

Russell, *The Principles of Mathematics* (1903), chapter X, §101, considers
classes that are not members of themselves. We impose one semantic equation
for a specified object. The quantifier ranges over the chosen domain in Lean.
This fragment provides neither arbitrary comprehension nor a theory of sets.
-/
namespace Russell

variable {D : Type}

/-- The atom `(x, y)` records membership of x in y. Both signs must agree. -/
def Clause (v : D × D → Evidence) (r : D) : Prop :=
  ∀ x, v (x, r) = (v (x, x)).neg

theorem diagonal {v : D × D → Evidence} {r : D} (lp : Admissible LP v)
    (h : Clause v r) : v (r, r) = Evidence.glut :=
  (lp_liar_iff _ (lp (r, r))).mp (h r)

/-- Requiring two-valued membership even just on the diagonal rules out the clause. -/
theorem no_bivalent_diagonal {v : D × D → Evidence} {r : D}
    (h : Clause v r) : ¬Bivalent (v (r, r)) :=
  fun b => no_bivalent_liar _ b (h r)

inductive Object where
  | empty
  | loop
  | russell

open Object

/-- The empty object is in Russell's class. The self-member is outside it. -/
def membership : Object × Object → Evidence
  | (russell, russell) => .glut
  | (empty, russell) | (loop, loop) => .trueOnly
  | _ => .falseOnly

theorem model : Admissible LP membership ∧ Clause membership russell := by
  constructor
  · rintro ⟨x, y⟩
    cases x <;> cases y <;> unfold LP <;> decide
  · intro x
    cases x <;> rfl

/-- The entire Russell column has three distinct statuses in one LP model. -/
theorem column :
    membership (empty, russell) = Evidence.trueOnly ∧
    membership (loop, russell) = Evidence.falseOnly ∧
    membership (russell, russell) = Evidence.glut :=
  ⟨rfl, rfl, diagonal model.1 model.2⟩

end Russell

/-!
## Which depot has the parcel?

The tracking system says north or south. A scan says the parcel is absent
from north. Can we conclude south? This uses the countervaluation for
disjunctive syllogism discussed by Ryan Simonelli, *Introduction to Logic*,
chapter 11, pp. 183–184. We ask what extra evidence would repair that step.
-/
namespace Parcel

variable {α : Type} {v : α → Evidence} {p q : Formula α}

/-- The semantic restriction concerns the eliminated option only. -/
theorem of_consistent (m : Models LP (pair (p.disj q) p.neg) v)
    (h : (eval v p).Consistent) : Holds v q := by
  obtain ⟨_, either, absent⟩ := models_pair_iff.mp m
  exact ((holds_disj ..).mp either).resolve_left (fun yes => h ⟨yes, absent⟩)

/-- The apparent object-language repair, ¬(p ∧ ¬p), is already LP-valid. -/
theorem check_valid (p : Formula α) : Valid LP (p.conj p.neg).neg := by
  apply valid_iff.mpr
  intro w lp
  change Holds w (p.neg.disj p)
  exact (holds_disj ..).mpr (Or.symm (eval_lp w p lp))

/-- Adding the check cannot strengthen the inference to any conclusion. -/
theorem check_redundant (Γ : Premises α) (p q : Formula α) :
    Entails LP (fun a => a = (p.conj p.neg).neg ∨ Γ a) q ↔ Entails LP Γ q := by
  constructor
  · exact fun h => Entails.cut (fun w m => valid_iff.mp (check_valid p) w m.admissible) h
  · exact fun h => h.weaken (fun _ a => .inr a)

inductive Depot where
  | north
  | south

abbrev north : Formula Depot := .atom .north
abbrev south : Formula Depot := .atom .south
abbrev reports := pair (north.disj south) north.neg

def conflicting : Depot → Evidence
  | .north => .glut
  | .south => .falseOnly

theorem counterexample : Countermodel LP reports south conflicting := by
  refine ⟨models_pair_iff.mpr ⟨?_, rfl, rfl⟩, Bool.false_ne_true⟩
  intro d
  cases d <;> unfold LP <;> decide

theorem check_fails :
    ¬ Entails LP (fun a => a = (north.conj north.neg).neg ∨ reports a) south :=
  fun h => counterexample.not_entails ((check_redundant reports north south).mp h)

/-- A reliable negative scan at north suffices even when the two southern
records disagree. The inferred location may still have negative support. -/
def corrected : Depot → Evidence
  | .north => .falseOnly
  | .south => .glut

theorem repaired :
    Models LP reports corrected ∧ (eval corrected north).Consistent ∧
      Holds corrected south ∧ Holds corrected south.neg := by
  have m : Models LP reports corrected := by
    refine models_pair_iff.mpr ⟨?_, rfl, rfl⟩
    intro d
    cases d <;> unfold LP <;> decide
  have h : (eval corrected north).Consistent := fun k => Bool.false_ne_true k.1
  exact ⟨m, h, of_consistent m h, rfl⟩

end Parcel
end Philosophy.Examples.Paradox
end
