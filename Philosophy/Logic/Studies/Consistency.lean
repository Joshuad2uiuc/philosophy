module

public import Philosophy.Examples.Paradox

/-!
# LP with an explicit consistency operator

Graham Priest, Koji Tanaka and Zach Weber, *Paraconsistent Logic*, SEP
[§3.5](https://plato.stanford.edu/entries/logic-paraconsistent/#LogiFormInco)
and [§3.6](https://plato.stanford.edu/entries/logic-paraconsistent/#ManyValuLogi).
The truth table for ○ and the three omission tests follow Lavinia Picollo,
[*Truth in a Logic of Formal Inconsistency*](https://doi.org/10.1093/jigpal/jzy059) (author manuscript, Definitions
11–13 and 16, Proposition 17). This is a propositional fragment of LP°.
We make no claim about a proof calculus, da Costa's C₁ or transparent truth.

Positive support designates a formula. Designating a contradiction in a
model leaves open the philosophical question of true contradictions.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Consistency
open Philosophy.Logic.Bilateral

/-- Extend the existing LP vocabulary. In particular, ○ can itself be negated
or nested, and its argument can be any formula of the extended language. -/
inductive Sentence (α : Type) where
  | atom (a : α)
  | neg (p : Sentence α)
  | conj (p q : Sentence α)
  | disj (p q : Sentence α)
  | circle (p : Sentence α)

variable {α : Type}

def value (v : α → Evidence) : Sentence α → Evidence
  | .atom a => v a
  | .neg p => (value v p).neg
  | .conj p q => (value v p).conj (value v q)
  | .disj p q => (value v p).disj (value v q)
  | .circle p =>
      let e := value v p
      Evidence.ofBool (!(e.positive && e.negative))

def designated (v : α → Evidence) (p : Sentence α) := (value v p).positive = true

def satisfies (v : α → Evidence) (Γ : Sentence α → Prop) :=
  Admissible LP v ∧ ∀ p, Γ p → designated v p

def follows (Γ : Sentence α → Prop) (p : Sentence α) :=
  ∀ v, satisfies v Γ → designated v p

theorem no_gap (v : α → Evidence) (ok : Admissible LP v) (p : Sentence α) :
    LP (value v p) := by
  induction p with
  | atom a => exact ok a
  | neg p ih => exact Or.symm ih
  | conj p q hp hq =>
    simp only [LP, value, Evidence.conj, Bool.and_eq_true, Bool.or_eq_true] at *
    rcases hp with t | f
    · exact hq.elim (fun u => .inl ⟨t,u⟩) (fun u => .inr (.inr u))
    · exact .inr (.inl f)
  | disj p q hp hq =>
    simp only [LP, value, Evidence.disj, Bool.and_eq_true, Bool.or_eq_true] at *
    rcases hp with t | f
    · exact .inl (.inl t)
    · exact hq.elim (fun u => .inl (.inr u)) (fun u => .inr ⟨f,u⟩)
  | circle p _ => exact ((bivalent_iff _).mp (show Bivalent (value v p.circle) from rfl)).1

theorem circle_iff (v : α → Evidence) (p : Sentence α) :
    designated v p.circle ↔ (value v p).Consistent := by
  simp [designated, value, Evidence.Consistent, Evidence.ofBool]
  cases (value v p).positive <;> simp

/-- Gentle explosion. The three premises together leave no admissible
assignment, whatever other premises are present. -/
theorem gentle_explosion {Γ : Sentence α → Prop} {p : Sentence α}
    (yes : Γ p) (no : Γ p.neg) (check : Γ p.circle) (q : Sentence α) :
    follows Γ q := by
  intro v h
  exact ((circle_iff v p).mp (h.2 _ check) ⟨h.2 _ yes,h.2 _ no⟩).elim

def both (p q : Sentence α) : Sentence α → Prop := fun a => a = p ∨ a = q

theorem pair_counterexample {v : α → Evidence} {p q r : Sentence α}
    (ok : Admissible LP v) (a : designated v p) (b : designated v q) (c : ¬ designated v r) :
    ¬ follows (both p q) r := by
  intro h
  refine c (h v ⟨ok,?_⟩)
  rintro _ (rfl | rfl)
  · exact a
  · exact b

/-- Every pair among a report, its denial and its consistency leaves open
an unrelated claim. Use the same two atoms in all three tests. -/
theorem alarm :
    let p := Sentence.atom true
    let q := Sentence.atom false
    ¬ follows (both p p.neg) q ∧ ¬ follows (both p.circle p) q ∧
    ¬ follows (both p.circle p.neg) q ∧
    ∀ r, follows (fun a => both p p.neg a ∨ a = p.circle) r := by
  intro p q
  let reads (e : Evidence) := fun b : Bool => if b then e else .falseOnly
  have ok (e : Evidence) (he : LP e) : Admissible LP (reads e) := by
    intro b
    cases b
    · exact .inr rfl
    · exact he
  exact ⟨pair_counterexample (ok .glut (.inl rfl)) rfl rfl Bool.false_ne_true,
         pair_counterexample (ok .trueOnly (.inl rfl)) rfl rfl Bool.false_ne_true,
         pair_counterexample (ok .falseOnly (.inr rfl)) rfl rfl Bool.false_ne_true,
         fun r => gentle_explosion (.inl (.inl rfl)) (.inl (.inr rfl)) (.inr rfl) r⟩

def embed : Formula α → Sentence α
  | .atom a => .atom a
  | .neg p => .neg (embed p)
  | .conj p q => .conj (embed p) (embed q)
  | .disj p q => .disj (embed p) (embed q)

theorem value_embed (v : α → Evidence) (p : Formula α) :
    value v (embed p) = eval v p := by
  induction p <;> simp_all [value,embed,eval]

theorem designated_embed (v : α → Evidence) (p : Formula α) :
    designated v (embed p) ↔ Holds v p := by
  rw [designated,value_embed]
  exact Iff.rfl

/-- Add ○ to the indicated formulas, retaining all the original premises. -/
def checked (Γ checks : Premises α) (a : Sentence α) :=
  (∃ p, Γ p ∧ a = embed p) ∨ ∃ p, checks p ∧ a = (embed p).circle

theorem checked_iff (v : α → Evidence) (Γ checks : Premises α) :
    satisfies v (checked Γ checks) ↔ Models LP Γ v ∧
      ∀ p, checks p → (eval v p).Consistent := by
  constructor
  · intro h
    refine ⟨⟨h.1,fun p hp => (designated_embed v p).mp (h.2 _ (.inl ⟨p,hp,rfl⟩))⟩,?_⟩
    intro p hp
    rw [← value_embed, ← circle_iff]
    exact h.2 _ (.inr ⟨p,hp,rfl⟩)
  · rintro ⟨m,c⟩
    refine ⟨m.admissible,?_⟩
    rintro _ (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact (designated_embed v p).mpr (m.holds p hp)
    · rw [circle_iff, value_embed]
      exact c p hp

/-- On the original language without additional checks this is exactly LP. -/
theorem conservative (Γ : Premises α) (q : Formula α) :
    follows (checked Γ (fun _ => False)) (embed q) ↔ Entails LP Γ q := by
  constructor
  · intro h v m
    exact (designated_embed v q).mp (h v ((checked_iff ..).mpr ⟨m,fun _ f => f.elim⟩))
  · intro h v m
    exact (designated_embed v q).mpr (h v ((checked_iff ..).mp m).1)


/-- Even designation of ○ cannot be captured in the old constant-free
language. Giving every atom both signs makes every old formula a glut. -/
theorem no_definition (p : Formula α) :
    ¬ ∃ q : Formula α, ∀ v, Admissible LP v →
      (Holds v q ↔ designated v (embed p).circle) := by
  let v : α → Evidence := fun _ => .glut
  have all (r : Formula α) : eval v r = .glut := by
    induction r with
    | atom a => rfl
    | neg r h => rw [eval, h]; rfl
    | conj r s hr hs => rw [eval, hr, hs]; rfl
    | disj r s hr hs => rw [eval, hr, hs]; rfl
  rintro ⟨q, h⟩
  have held : Holds v q := by rw [Holds, all]; rfl
  have c := (circle_iff ..).mp ((h v (fun _ => .inl rfl)).mp held)
  rw [value_embed, all] at c
  exact c ⟨rfl, rfl⟩

open Philosophy.Examples.Paradox.Parcel in
/-- A disjunctive report and a negative scan. Compare the old LP formula
¬(north ∧ ¬north), ○south and ○north. Only the last restores the inference.
A witness with conflicting records at south shows what remains unsettled. -/
theorem parcel :
    ¬ Entails LP (fun a => a = (north.conj north.neg).neg ∨ reports a) south ∧
    ¬ follows (checked reports (fun a => a = south)) (embed south) ∧
    follows (checked reports (fun a => a = north)) (embed south) ∧
    satisfies corrected (checked reports (fun a => a = north)) ∧
    designated corrected (embed south).neg := by
  refine ⟨check_fails, ?_, ?_, ?_, repaired.2.2.2⟩
  · intro h
    apply counterexample.fails
    apply (designated_embed ..).mp
    apply h conflicting
    refine (checked_iff ..).mpr ⟨counterexample.models, ?_⟩
    rintro _ rfl
    exact fun bad => counterexample.fails bad.1
  · intro v m
    obtain ⟨base, c⟩ := (checked_iff ..).mp m
    exact (designated_embed ..).mpr (of_consistent base (c north rfl))
  · refine (checked_iff ..).mpr ⟨repaired.1, ?_⟩
    rintro _ rfl
    exact repaired.2.1

/-- A bivalent model supplies certificates for all of its premises. -/
theorem certify {v : α → Evidence} {Γ : Premises α} (m : Models Bivalent Γ v) :
    satisfies v (checked Γ Γ) := by
  refine (checked_iff ..).mpr ⟨⟨?_, m.holds⟩, ?_⟩
  · exact fun a => ((bivalent_iff _).mp (m.admissible a)).1
  · exact fun p _ => ((bivalent_iff _).mp (eval_bivalent v p m.admissible)).2

/-- Delete the negative sign of each atomic glut. Since every checked
premise is consistent, monotonicity prevents it from becoming false. -/
theorem extract {v : α → Evidence} {Γ : Premises α} (m : satisfies v (checked Γ Γ)) :
    ∃ w, Models Bivalent Γ w ∧ ∀ r, (eval w r).Below (eval v r) := by
  obtain ⟨base, checks⟩ := (checked_iff ..).mp m
  let w := Evidence.ofBool ∘ (Evidence.positive ∘ v)
  have b : Admissible Bivalent w := fun _ => rfl
  have below (r : Formula α) : (eval w r).Below (eval v r) :=
    eval_mono (fun a => bivalent_below _ (base.admissible a)) r
  refine ⟨w, ⟨b, ?_⟩, below⟩
  intro p hp
  exact (((bivalent_iff _).mp (eval_bivalent w p b)).1).resolve_right
    (fun neg => checks p hp ⟨base.holds p hp, (below p).2 neg⟩)

/-- Require consistency of each whole premise of the original language.
The argument need not hold for formulas containing ○. -/
theorem classical_recovery (Γ : Premises α) (q : Formula α) :
    follows (checked Γ Γ) (embed q) ↔ BooleanEntails Γ q := by
  rw [← classical_iff_boolean]
  constructor
  · exact fun h v m => (designated_embed ..).mp (h v (certify m))
  intro h v m
  obtain ⟨w, model, below⟩ := extract m
  exact (designated_embed ..).mpr ((below q).1 (h w model))

namespace Sensor

abbrev power : Formula Bool := .atom true
abbrev signal : Formula Bool := .atom false
abbrev reports := pair (power.disj signal) (power.neg.disj signal)

theorem boolean_signal : BooleanEntails reports signal := by
  apply classical_iff_boolean.mp
  intro v m
  obtain ⟨ok, first, second⟩ := models_pair_iff.mp m
  rcases (holds_disj ..).mp first with hp | hs
  · exact ((holds_disj ..).mp second).resolve_left
      (fun n => ((bivalent_iff _).mp (eval_bivalent v power ok)).2 ⟨hp, n⟩)
  · exact hs

/-- Power is disputed. Only the value assigned to the signal changes. -/
def noisy (b : Bool) : Evidence := if b then .glut else .trueOnly
def failed (b : Bool) : Evidence := if b then .glut else .falseOnly

/-- Power or signal, and no power or signal. Checking both reports suffices
even with conflicting power records. Checking the signal alone fails. -/
theorem consensus :
    follows (checked reports reports) (embed signal) ∧
    satisfies noisy (checked reports reports) ∧
    ¬ designated noisy (embed power).circle ∧
    ¬ follows (checked reports (fun q => q = signal)) (embed signal) := by
  refine ⟨(classical_recovery ..).mpr boolean_signal, ?_, Bool.false_ne_true, ?_⟩
  · refine (checked_iff ..).mpr ⟨models_pair_iff.mpr ⟨?_, rfl, rfl⟩, ?_⟩
    · intro b
      cases b <;> unfold LP <;> decide
    · rintro _ (rfl | rfl) <;> exact fun c => Bool.false_ne_true c.2
  · intro h
    apply Bool.false_ne_true
    change designated failed (embed signal)
    apply h failed
    refine (checked_iff ..).mpr ⟨models_pair_iff.mpr ⟨?_, rfl, rfl⟩, ?_⟩
    · intro b
      cases b <;> unfold LP <;> decide
    · rintro _ rfl
      exact fun c => Bool.false_ne_true c.1

end Sensor
end Philosophy.Logic.Studies.Consistency
end
