module

public import Init

/-!
# Peirce’s Alpha existential graphs

A blank sheet asserts truth. Writing two graphs side by side asserts both.
Enclosing a region in a cut denies its contents. The tree records nesting,
with explicit permissions to rearrange the layout within an area.

The three permissions in Peirce's 1906 *Prolegomena* (CP 4.565–567)
motivate the calculus. We use only propositional graphs. Iteration can
copy into the same area or deeper inside it, outside the source token.
This uses Peirce's inclusive rule. Shin's reformulation in “Peirce’s
Deductive Logic” §2.2 instead states local rules for adjacent areas.

The conditional and its introduction and elimination rules are derived
from operations on cuts. The soundness proof also rules out an attempted
deiteration between separate regions.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Graphs

inductive Graph where
  | blank
  | atom (name : Nat)
  | beside (left right : Graph)
  | cut (inside : Graph)
open Graph

def eval (v : Nat → Bool) : Graph → Bool
  | blank => true
  | atom n => v n
  | beside p q => eval v p && eval v q
  | cut p => !eval v p

def Entails (p q : Graph) : Prop :=
  ∀ v, eval v p = true → eval v q = true

/-- One open place. Crossing a cut reverses polarity. Crossing another
graph at the same level does not. -/
inductive Area where
  | here
  | inside (c : Area)
  | left (c : Area) (q : Graph)
  | right (p : Graph) (c : Area)

def Area.fill : Area → Graph → Graph
  | .here, p => p
  | .inside c, p => cut (c.fill p)
  | .left c r, p => beside (c.fill p) r
  | .right r c, p => beside r (c.fill p)

def Area.even : Area → Bool
  | .here => true
  | .inside c => !c.even
  | .left c _ => c.even
  | .right _ c => c.even


theorem Area.same_value (c : Area) {p q : Graph} (v : Nat → Bool) (h : eval v p = eval v q) :
    eval v (c.fill p) = eval v (c.fill q) := by
  induction c <;> simp only [Area.fill, eval, *]

/-- The copy of p cannot affect the value of its enclosing graph when
the source p is also asserted beside that graph. -/
theorem iteration_value (p q : Graph) (c : Area) (v : Nat → Bool) :
    eval v (beside p (c.fill (beside p q))) = eval v (beside p (c.fill q)) := by
  cases e : eval v p with
  | false => simp only [eval, e, Bool.false_and]
  | true =>
    have h : eval v (beside p q) = eval v q := by rw [eval, e, Bool.true_and]
    rw [eval, eval, c.same_value v h]

/-- The direction of a transformation is reversed by enclosing both
endpoints in one cut. Thus deletion also gives insertion in odd areas.
Tree order and grouping carry no extra meaning. -/
inductive Derives : Graph → Graph → Prop where
  | refl (p) : Derives p p
  | trans {p q r} (first : Derives p q) (second : Derives q r) : Derives p r
  | frame {p q} (r) (d : Derives p q) : Derives (beside r p) (beside r q)
  | reverse {p q} (d : Derives p q) : Derives (cut q) (cut p)
  | exchange (p q) : Derives (beside p q) (beside q p)
  | regroup (p q r) : Derives (beside (beside p q) r) (beside p (beside q r))
  | pad (p) : Derives p (beside p blank)
  | erase (p q) : Derives (beside p q) q
  | iterate (p q) (c : Area) :
      Derives (beside p (c.fill q)) (beside p (c.fill (beside p q)))
  | deiterate (p q) (c : Area) :
      Derives (beside p (c.fill (beside p q))) (beside p (c.fill q))
  | enclose (p) : Derives p (cut (cut p))
  | openPair (p) : Derives (cut (cut p)) p

variable {p q r : Graph}

theorem Derives.sound (d : Derives p q) : Entails p q := by
  induction d with
  | refl => exact fun _ h => h
  | trans _ _ ih jh => exact fun v h => jh v (ih v h)
  | frame _ _ ih =>
    intro v h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨a, ih v b⟩
  | reverse _ ih =>
    intro v h
    rw [eval, Bool.not_eq_true', Bool.eq_false_iff] at h ⊢
    exact fun y => h (ih v y)
  | exchange =>
    intro v h
    rw [eval, Bool.and_comm]
    exact h
  | regroup =>
    intro v h
    simpa only [eval, Bool.and_assoc] using h
  | pad => exact fun _ h => Bool.and_eq_true_iff.mpr ⟨h, rfl⟩
  | erase => exact fun _ h => (Bool.and_eq_true_iff.mp h).2
  | iterate =>
    intro v h
    rw [iteration_value]
    exact h
  | deiterate =>
    intro v h
    rw [iteration_value] at h
    exact h
  | enclose =>
    intro v h
    rw [eval, eval, Bool.not_not]
    exact h
  | openPair =>
    intro v h
    rwa [eval, eval, Bool.not_not] at h

theorem Derives.on_left (d : Derives p q) (r : Graph) :
    Derives (beside p r) (beside q r) :=
  .trans (.exchange _ _) (.trans (.frame _ d) (.exchange _ _))

/-- A whole derivation can be transported through arbitrary surroundings. -/
theorem Derives.in_area (d : Derives p q) (c : Area) :
    (c.even = true → Derives (c.fill p) (c.fill q)) ∧
    (c.even = false → Derives (c.fill q) (c.fill p)) := by
  induction c with
  | here => exact ⟨fun _ => d, fun e => (Bool.false_ne_true e.symm).elim⟩
  | inside _ ih =>
    rw [Area.even, Bool.not_eq_true', Bool.not_eq_false']
    exact ⟨fun e => (ih.2 e).reverse, fun e => (ih.1 e).reverse⟩
  | left _ r ih => exact ⟨fun e => (ih.1 e).on_left r, fun e => (ih.2 e).on_left r⟩
  | right r _ ih => exact ⟨fun e => .frame r (ih.1 e), fun e => .frame r (ih.2 e)⟩

theorem erasure_and_insertion (p q : Graph) (c : Area) :
    (c.even = true → Derives (c.fill (beside p q)) (c.fill q)) ∧
    (c.even = false → Derives (c.fill q) (c.fill (beside p q))) :=
  (Derives.erase p q).in_area c

/-- With the usual square brackets for cuts this graph reads [p [q]]. -/
def conditional (p q : Graph) := cut (beside p (cut q))

theorem conditional_reading (v : Nat → Bool) (p q : Graph) :
    eval v (conditional p q) = true ↔ (eval v p = true → eval v q = true) := by
  simp only [conditional, eval]
  cases eval v p <;> cases eval v q <;> decide

/-- From p [p [q]], the outer p lets us remove the inner p. This leaves
p [[q]], so erasing p and opening the double cut gives q. -/
theorem detachment (p q : Graph) : Derives (beside p (conditional p q)) q :=
  .trans (.deiterate p (cut q) (.inside .here))
    (.trans (.erase p _) (.openPair q))

/-- Introduce a conditional by enclosing the sheet twice, inserting p
between the cuts and copying it into the innermost area. -/
theorem conditional_rule (g p q : Graph) :
    Derives g (conditional p q) ↔ Derives (beside p g) q := by
  constructor
  · intro d
    exact (Derives.frame p d).trans (detachment p q)
  · intro d
    have start := (Derives.enclose g).trans (Derives.erase p (cut g)).reverse
    have copy := (Derives.deiterate p g (.inside .here)).reverse
    exact (start.trans copy).trans (Derives.frame p d.reverse).reverse

theorem regroup_left (p q r : Graph) :
    Derives (beside p (beside q r)) (beside (beside p q) r) :=
  .trans (.exchange _ _) (.trans (.regroup _ _ _)
    (.trans (.exchange _ _) (.trans (.regroup _ _ _) (.exchange _ _))))

/-- Two nested-cut conditionals on the same sheet compose. -/
theorem chain (p q r : Graph) :
    Derives (beside (conditional p q) (conditional q r)) (conditional p r) := by
  apply (conditional_rule ..).mpr
  exact (regroup_left _ _ _).trans
    (((detachment p q).on_left _).trans (detachment q r))

/-- At one cut, insertion is safe. The attempted reverse would infer that
q is false just because p and q are not both true. -/
theorem odd_boundary :
    let p := atom 0
    let q := atom 1
    Derives (cut q) (cut (beside p q)) ∧ ¬ Derives (cut (beside p q)) (cut q) := by
  intro p q
  refine ⟨(erasure_and_insertion p q (.inside .here)).2 rfl, ?_⟩
  intro h
  exact Bool.false_ne_true (h.sound (fun n => n == 1) rfl)

/-- Keeping p on the sheet licenses removal of a copy under a cut.
A second occurrence in a separate cut does not supply that license.
With p false and q true, both initial cuts hold but the final cut on q fails. -/
theorem sibling_boundary :
    (∀ p q, Derives (beside p (cut (beside p q))) (beside p (cut q))) ∧
    ¬ Derives (beside (cut (atom 0)) (cut (beside (atom 0) (atom 1))))
        (beside (cut (atom 0)) (cut (atom 1))) :=
  ⟨fun p q => .deiterate p q (.inside .here),
    fun h => Bool.false_ne_true (h.sound (fun n => n == 1) rfl)⟩

end Philosophy.Logic.Studies.Graphs
