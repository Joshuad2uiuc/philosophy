module

public import Init

/-!
# Evaluation games and dialogical challenges

Hodges and Väänänen, *Logic and Games*, §§3–4, describe choices for quantifiers
and connectives and the effect of withholding a previous move. We first interpret
positive formulas on a two-element domain. Then we change games. In the tradition
of Lorenzen and Lorenz, an atomic assertion by the proponent needs a prior statement
by the opponent. We specialize the rules in Clerbout and McConaughey, *Dialogical
Logic*, §§2.1.1–2.1.2, to two ranks fixed at one and a small class of implications.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Dialogue

namespace Evaluation

/-- The atomic test already includes its interpretation. Branches substitute the
two possible values of a bound variable. -/
inductive Sentence where
  | atom (test : Prop)
  | every (body : Bool → Sentence)
  | someValue (body : Bool → Sentence)

open Sentence

def disj (left right : Sentence) : Sentence :=
  someValue (fun i => if i then right else left)

def TrueIn : Sentence → Prop
  | atom p => p
  | every f => ∀ x, TrueIn (f x)
  | someValue f => ∃ x, TrueIn (f x)

/-- A verifier chooses at an existential and prepares two continuations at a
universal. The winning relation rejects plans of the wrong shape. -/
inductive Plan where
  | finish
  | choose (value : Bool) (rest : Plan)
  | respond (onFalse onTrue : Plan)

inductive Wins : Sentence → Plan → Prop where
  | done {p : Prop} (correct : p) : Wins (.atom p) .finish
  | witness {f : Bool → Sentence} (x : Bool) {p : Plan} (h : Wins (f x) p) :
      Wins (.someValue f) (.choose x p)
  | answer {f : Bool → Sentence} {p q : Plan}
      (l : Wins (f false) p) (r : Wins (f true) q) : Wins (.every f) (.respond p q)

def Verifiable (s : Sentence) : Prop := ∃ p, Wins s p

/-- On this domain we can assemble the two required continuations directly. -/
theorem verification_iff_truth (s : Sentence) : Verifiable s ↔ TrueIn s := by
  induction s with
  | atom p =>
    constructor
    · rintro ⟨_, h⟩
      cases h with | done ok => exact ok
    · exact fun h => ⟨_, .done h⟩
  | every f ih =>
    constructor
    · rintro ⟨_, h⟩
      cases h with
      | answer l r =>
        intro x
        cases x
        · exact (ih false).mp ⟨_, l⟩
        · exact (ih true).mp ⟨_, r⟩
    · intro h
      obtain ⟨_, l⟩ := (ih false).mpr (h false)
      obtain ⟨_, r⟩ := (ih true).mpr (h true)
      exact ⟨_, .answer l r⟩
  | someValue f ih =>
    constructor
    · rintro ⟨_, h⟩
      cases h with
      | witness x w => exact ⟨x, (ih x).mp ⟨_, w⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨_, w⟩ := (ih x).mpr hx
      exact ⟨_, .witness x w⟩

/-- A choice of disjunct can depend on the object selected by the challenger.
Committing to a single universal disjunct loses that dependence. -/
theorem disjunction_timing :
    Verifiable (every fun x => disj (atom (x = false)) (atom (x = true))) ∧
    ¬ Verifiable (disj (every fun x => atom (x = false)) (every fun x => atom (x = true))) := by
  constructor
  · exact ⟨_, .answer (.witness false (.done rfl)) (.witness true (.done rfl))⟩
  · rw [verification_iff_truth]
    simp [TrueIn, disj]

/-- The challenger chooses x, then the verifier chooses y. -/
def challenge (r : Bool → Bool → Prop) : Sentence :=
  every (fun x => someValue (fun y => atom (r x y)))

/-- When x is hidden, the same continuation must work for both moves. -/
def BlindWin (r : Bool → Bool → Prop) : Prop :=
  ∃ p, Wins (challenge r) (.respond p p)

/-- A winning opening for the challenger defeats every possible reply. -/
def Refutable (r : Bool → Bool → Prop) : Prop :=
  ∃ x, ∀ y, ¬ r x y

theorem blind_iff_common_reply (r : Bool → Bool → Prop) :
    BlindWin r ↔ ∃ y, ∀ x, r x y := by
  constructor
  · rintro ⟨p, h⟩
    cases h with
    | answer l u =>
      cases l with
      | witness y w =>
        cases u with
        | witness _ v =>
          cases w with
          | done a =>
            cases v with
            | done b =>
              refine ⟨y, ?_⟩
              intro x
              cases x
              · exact a
              · exact b
  · rintro ⟨y, h⟩
    exact ⟨_, .answer (.witness y (.done (h false))) (.witness y (.done (h true)))⟩

/-- The matching game in Hodges and Väänänen §4. Losing the ability to see the
opening blocks verification without giving the challenger a winning opening. -/
theorem hidden_match :
    Verifiable (challenge Eq) ∧ ¬ BlindWin Eq ∧ ¬ Refutable Eq := by
  refine ⟨⟨_, .answer (.witness false (.done rfl)) (.witness true (.done rfl))⟩, ?_, ?_⟩
  · rw [blind_iff_common_reply]
    rintro ⟨y, h⟩
    exact Bool.false_ne_true ((h false).trans (h true).symm)
  · rintro ⟨x, h⟩
    exact h x rfl

end Evaluation

namespace Debate

/-- The consequent of an implication whose antecedent is a conjunction of two atoms. -/
inductive Demand (Atom : Type) where
  | single (a : Atom)
  | pair (a b : Atom)

variable {Atom : Type}

/-- After the opponent has challenged the implication by stating its antecedent,
the proponent has one chance to query that conjunction. The opponent must answer
the requested side. The resulting atom is recorded as `some a`, spending the query.

The proponent may also defend immediately. A conjunction gives the opponent the
choice of which conjunct to request, so both continuations must win. A legal atomic
answer ends the play since the opponent has no challenge left. With `copy = true`
the answer must have been stated by the opponent. -/
inductive Win (copy : Bool) (offer : Bool → Atom) : Option Atom → Demand Atom → Prop where
  | query {goal : Demand Atom} (side : Bool)
      (next : Win copy offer (some (offer side)) goal) :
      Win copy offer none goal
  | defend {seen : Option Atom} {a b : Atom}
      (left : Win copy offer seen (.single a)) (right : Win copy offer seen (.single b)) :
      Win copy offer seen (.pair a b)
  | state {seen : Option Atom} {a : Atom} (legal : copy = false ∨ seen = some a) :
      Win copy offer seen (.single a)

/-- After spending the query, only the atom actually obtained can be copied. -/
theorem spent {offer : Bool → Atom} {a b : Atom} :
    Win true offer (some a) (.single b) ↔ a = b := by
  constructor
  · intro h
    cases h with
    | state legal => simp at legal; exact legal
  · rintro rfl
    exact .state (.inr rfl)

/-- Projection works exactly for atoms available from one of the two requests. -/
theorem projection (offer : Bool → Atom) (a : Atom) :
    Win true offer none (.single a) ↔ ∃ side, offer side = a := by
  constructor
  · intro h
    cases h with
    | query side next => exact ⟨side, spent.mp next⟩
    | state legal => simp at legal
  · rintro ⟨side, h⟩
    exact .query side (spent.mpr h)

/-- For (a ∧ b) → (b ∧ a), first defend with the conjunction. Wait for the
opponent's choice, then request the matching atom. Querying early cannot cover
both demands when a and b differ. -/
theorem wait_to_query (offer : Bool → Atom) (different : offer false ≠ offer true) :
    let goal := Demand.pair (offer true) (offer false)
    Win true offer none goal ∧ ¬ ∃ side, Win true offer (some (offer side)) goal := by
  constructor
  · exact .defend ((projection _ _).mpr ⟨true, rfl⟩) ((projection _ _).mpr ⟨false, rfl⟩)
  · rintro ⟨_, h⟩
    cases h with
    | defend left right => exact different ((spent.mp right).symm.trans (spent.mp left))

/-- With a fresh conjunct, the opponent can request the one atom unavailable
to copy. Lifting the formal rule alone changes the outcome. -/
theorem fresh_conjunct (offer : Bool → Atom) (extra : Atom)
    (fresh : ∀ side, offer side ≠ extra) :
    let goal := Demand.pair (offer false) extra
    ¬ Win true offer none goal ∧ Win false offer none goal := by
  constructor
  · intro h
    cases h with
    | query side next =>
      cases next with
      | defend _ right => exact fresh side (spent.mp right)
    | defend _ right =>
      obtain ⟨side, h⟩ := (projection _ _).mp right
      exact fresh side h
  · exact .defend (.state (.inl rfl)) (.state (.inl rfl))

end Debate

end Philosophy.Logic.Studies.Dialogue
