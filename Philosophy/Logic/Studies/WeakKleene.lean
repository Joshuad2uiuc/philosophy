module

public import Philosophy.Logic.Bilateral.Comparison

/-!
# Two consequences from the weak Kleene tables

Marcos, Přenosil and Egré, *Many-Valued Logic* §2.2, give both preservation
tests. We use one conclusion, the shared propositional syntax, and arbitrary
premise sets. A mask specifies the atoms that have a Boolean value. Every
compound containing an unassigned atom has the third value.

Compare Ciuni and Carrara (2016), Table 1, Theorem 14 and p. 174, and Bonzio,
Moraschini and Pra Baldi (2020), Introduction, Definition 10 and Example 11.
For Bochvar consequence, the atom condition in the comparison on p. 174
needs a qualification for premises with no Boolean model.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.WeakKleene
open Philosophy.Logic.Bilateral

universe u
variable {α : Type u}

def ready (d : α → Bool) : Formula α → Bool
  | .atom x => d x
  | .neg p => ready d p
  | .conj p q | .disj p q => ready d p && ready d q

/-- The bits b at atoms outside the mask d serve only as padding. -/
def value (d b : α → Bool) (p : Formula α) : Option Bool :=
  if ready d p then some (boolean b p) else none

/-- Every three-valued assignment on atoms can be represented this way. -/
theorem represent (v : α → Option Bool) (a : α) :
    value (fun x => (v x).isSome) (fun x => (v x).getD false) (.atom a) = v a := by
  unfold value
  rw [ready, boolean]
  cases v a <;> rfl

theorem ready_iff (d : α → Bool) (p : Formula α) :
    ready d p = true ↔ ∀ a, Formula.Occurs a p → d a = true := by
  induction p with
  | atom x => exact ⟨fun hx _ e => e.symm ▸ hx, fun all => all x rfl⟩
  | neg _ ih => exact ih
  | conj p q hp hq | disj p q hp hq =>
    rw [ready, Bool.and_eq_true, hp, hq]
    exact ⟨fun h a e => Or.elim e (h.1 a) (h.2 a),
      fun h => ⟨fun a e => h a (Or.inl e), fun a e => h a (Or.inr e)⟩⟩

/-- The binary table discards the whole result if either input is missing. -/
def lift₂ (f : Bool → Bool → Bool) (x y : Option Bool) : Option Bool :=
  x.bind fun a => y.map (f a)

theorem value_neg (d b : α → Bool) (p : Formula α) :
    value d b (.neg p) = (value d b p).map Bool.not := by
  unfold value
  rw [ready, boolean]
  cases ready d p <;> rfl

theorem value_conj (d b : α → Bool) (p q : Formula α) :
    value d b (.conj p q) = lift₂ Bool.and (value d b p) (value d b q) := by
  unfold value
  rw [ready, boolean]
  cases ready d p <;> cases ready d q <;> rfl

theorem value_disj (d b : α → Bool) (p q : Formula α) :
    value d b (.disj p q) = lift₂ Bool.or (value d b p) (value d b q) := by
  unfold value
  rw [ready, boolean]
  cases ready d p <;> cases ready d q <;> rfl

theorem padding {d b c : α → Bool} (p : Formula α)
    (agree : ∀ a, d a = true → b a = c a) : value d b p = value d c p := by
  induction p with
  | atom x =>
    unfold value
    rw [ready, boolean, boolean]
    cases h : d x with
    | false => rfl
    | true => rw [agree x h]
  | neg _ ih => rw [value_neg, value_neg, ih]
  | conj _ _ hp hq => rw [value_conj, value_conj, hp, hq]
  | disj _ _ hp hq => rw [value_disj, value_disj, hp, hq]

theorem true_iff (d b : α → Bool) (p : Formula α) :
    value d b p = some true ↔ ready d p = true ∧ boolean b p = true := by
  unfold value
  cases ready d p <;> cases boolean b p <;> decide

theorem nonfalse_iff (d b : α → Bool) (p : Formula α) :
    value d b p ≠ some false ↔ (ready d p = true → boolean b p = true) := by
  unfold value
  cases ready d p <;> cases boolean b p <;> decide

/-- Bochvar consequence preserves truth alone. -/
def B3 (Γ : Premises α) (p : Formula α) : Prop :=
  ∀ d b, (∀ q, Γ q → value d b q = some true) → value d b p = some true

/-- Paraconsistent weak Kleene consequence designates truth and the third value. -/
def PWK (Γ : Premises α) (p : Formula α) : Prop :=
  ∀ d b, (∀ q, Γ q → value d b q ≠ some false) → value d b p ≠ some false

def occursIn (a : α) (Γ : Premises α) : Prop := ∃ q, Γ q ∧ Formula.Occurs a q

def BooleanModelExists (Γ : Premises α) : Prop :=
  ∃ b : α → Bool, ∀ q, Γ q → boolean b q = true

theorem b3_of_boolean {Γ : Premises α} {p : Formula α}
    (entails : BooleanEntails Γ p)
    (cover : BooleanModelExists Γ → ∀ a, Formula.Occurs a p → occursIn a Γ) : B3 Γ p := by
  intro d b holds
  have model := fun q hq => ((true_iff ..).mp (holds q hq)).2
  refine (true_iff ..).mpr ⟨(ready_iff ..).mpr ?_, entails b model⟩
  intro a ha
  obtain ⟨q, hq, aq⟩ := cover ⟨b, model⟩ a ha
  exact (ready_iff ..).mp ((true_iff ..).mp (holds q hq)).1 a aq

/-- A Boolean model lets us withhold precisely the atoms outside the premises.
No such witness exists for an unsatisfiable premise set. -/
theorem b3_iff (Γ : Premises α) (p : Formula α) :
    B3 Γ p ↔ BooleanEntails Γ p ∧
      (BooleanModelExists Γ → ∀ a, Formula.Occurs a p → occursIn a Γ) := by
  constructor
  · intro h
    constructor
    · intro b holds
      have all (q : Formula α) : ready (fun _ => true) q = true :=
        (ready_iff _ _).mpr fun _ _ => rfl
      exact ((true_iff ..).mp (h (fun _ => true) b fun q hq =>
        (true_iff ..).mpr ⟨all q, holds q hq⟩)).2
    · classical
      rintro ⟨b, holds⟩ a ha
      let d := fun x => decide (occursIn x Γ)
      have marked : ready d p = true := by
        refine ((true_iff ..).mp (h d b ?_)).1
        intro q hq
        exact (true_iff ..).mpr ⟨(ready_iff ..).mpr fun x hx =>
          decide_eq_true (show occursIn x Γ from ⟨q, hq, hx⟩), holds q hq⟩
      exact of_decide_eq_true ((ready_iff ..).mp marked a ha)
  · exact fun h => b3_of_boolean h.1 h.2

/-- Keep exactly those premises whose atoms all occur in the conclusion. -/
def within (Γ : Premises α) (p : Formula α) : Premises α :=
  fun q => Γ q ∧ ∀ a, Formula.Occurs a q → Formula.Occurs a p

theorem pwk_of_boolean {Γ : Premises α} {p : Formula α}
    (entails : BooleanEntails (within Γ p) p) : PWK Γ p := by
  intro d b holds
  refine (nonfalse_iff ..).mpr fun marked => entails b ?_
  rintro q ⟨hq, inside⟩
  exact (nonfalse_iff ..).mp (holds q hq) ((ready_iff ..).mpr fun a ha =>
    (ready_iff ..).mp marked a (inside a ha))

/-- Marking precisely the conclusion's atoms makes every excluded premise
take the third value. Conversely, in a countermodel the conclusion must be
false, so every atom in every retained premise has a Boolean value. -/
theorem pwk_iff (Γ : Premises α) (p : Formula α) :
    PWK Γ p ↔ BooleanEntails (within Γ p) p := by
  constructor
  · classical
    intro h b holds
    let d := fun x => decide (Formula.Occurs x p)
    have marked : ready d p = true :=
      (ready_iff ..).mpr fun _ hx => decide_eq_true hx
    refine (nonfalse_iff ..).mp (h d b ?_) marked
    intro q hq
    refine (nonfalse_iff ..).mpr fun r => holds q ⟨hq, ?_⟩
    exact fun x hx => of_decide_eq_true ((ready_iff ..).mp r x hx)
  · exact pwk_of_boolean

/-- The same test expressed using a sufficient subset, possibly empty. -/
theorem pwk_subset_iff (Γ : Premises α) (p : Formula α) :
    PWK Γ p ↔ ∃ Δ : Premises α, (∀ q, Δ q → Γ q) ∧
      (∀ a, occursIn a Δ → Formula.Occurs a p) ∧ BooleanEntails Δ p := by
  rw [pwk_iff]
  constructor
  · intro h
    refine ⟨within Γ p, fun _ e => e.1, ?_, h⟩
    rintro a ⟨q, hq, ha⟩
    exact hq.2 a ha
  · rintro ⟨Δ, sub, cover, h⟩ b holds
    exact h b fun q hq => holds q ⟨sub q hq, fun a ha => cover a ⟨q, hq, ha⟩⟩

namespace Examples

/-- Two different atoms. The Boolean labels name the atoms independently
of the truth values assigned to them. -/
abbrev p : Formula Bool := .atom false
abbrev q : Formula Bool := .atom true

/-- Mask only p as available. Even with p true the disjunction is missing. -/
theorem b3_addition_fails : ¬ B3 (fun r => r = p) (.disj p q) := by
  intro add
  have result := add Bool.not (fun _ => true) (by rintro _ rfl; rfl)
  change none = some true at result
  cases result

/-- Adding excluded middle as a true premise forces all atoms of the
added disjunct to be available, whatever their Boolean values. -/
theorem b3_addition_restored (x y : Formula α) :
    B3 (pair x (.disj y y.neg)) (.disj x y) := by
  apply b3_of_boolean
  · intro b holds
    rw [boolean, holds x (Or.inl rfl)]
    rfl
  · intro _ a ha
    rcases ha with left | right
    · exact ⟨x, Or.inl rfl, left⟩
    · exact ⟨.disj y y.neg, Or.inr rfl, Or.inl right⟩

/-- Even a fresh atom follows in B3 when no valuation makes both
premises true. This is the exception to the atom requirement. -/
theorem b3_fresh_consequence :
    B3 (pair p p.neg) q ∧ ¬ occursIn true (pair p p.neg) := by
  have impossible : ¬ BooleanModelExists (pair p p.neg) := by
    rintro ⟨b, holds⟩
    have opposite := holds p.neg (Or.inr rfl)
    rw [boolean, holds p (Or.inl rfl)] at opposite
    exact Bool.false_ne_true opposite
  constructor
  · exact b3_of_boolean (fun b h => (impossible ⟨b, h⟩).elim)
      (fun existsModel => (impossible existsModel).elim)
  · rintro ⟨r, rfl | rfl, e⟩ <;> exact Bool.false_ne_true (Eq.symm e)

/-- A false first conjunct can be hidden by a missing second conjunct. -/
theorem pwk_projection_fails : ¬ PWK (fun r => r = .conj p q) p := by
  intro project
  apply project Bool.not (fun _ => false) _ rfl
  rintro _ rfl
  exact (show (none : Option Bool) ≠ some false from by decide)

/-- A missing p and a false q refute explosion in PWK. -/
theorem pwk_explosion_fails : ¬ PWK (pair p p.neg) q := by
  intro explode
  apply explode id (fun _ => false) _ rfl
  rintro _ (rfl | rfl) <;> exact (show (none : Option Bool) ≠ some false from by decide)

/-- A contradiction can force a disjunction classically equivalent to y
once the disjunction contains the atoms of the contradiction. -/
theorem pwk_expanded_conclusion (x y : Formula α) :
    PWK (pair x x.neg) (.disj y (.conj x x.neg)) := by
  apply pwk_of_boolean
  intro b holds
  have pos := holds x ⟨Or.inl rfl, fun _ ha => Or.inr (Or.inl ha)⟩
  have neg := holds x.neg ⟨Or.inr rfl, fun _ ha => Or.inr (Or.inr ha)⟩
  rw [boolean, pos] at neg
  exact (Bool.false_ne_true neg).elim

end Examples
end Philosophy.Logic.Studies.WeakKleene
end
