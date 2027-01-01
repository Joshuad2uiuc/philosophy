module

public import Std

/-!
# Probability constraints and inductive support

The SEP entries *Logic and Probability* (Demey, Kooi and Sack, §2.2)
and *Inductive Logic* (Hawthorne, §1.4) motivate two different questions.
How much uncertainty can a valid argument pass on? How does learning
evidence affect support for one of two competing hypotheses?

A nonempty list of tickets gives each world weight proportional to its
multiplicity. Events are Boolean predicates. Counts share a denominator
within a model. Conditional probabilities use the count of the evidence
instead. We compare fractions by cross multiplication with positive
denominators. No independence assumption enters the general results.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Probability

universe u

abbrev Event (W : Type u) := W → Bool

structure Model (W : Type u) where
  tickets : List W
  positive : 0 < tickets.length

variable {W : Type u}

def mass (m : Model W) (p : Event W) : Nat := m.tickets.countP p

def opposite (p : Event W) : Event W := fun w => !(p w)

def both (p q : Event W) : Event W := fun w => p w && q w

def implies (p q : Event W) : Event W := fun w => !(p w) || q w

theorem split_mass (m : Model W) (e h : Event W) :
    mass m (both e h) + mass m (both e (opposite h)) = mass m e := by
  unfold mass both opposite
  generalize m.tickets = xs
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    simp only [List.countP_cons]
    cases e w <;> cases h w <;> simp <;> omega

theorem total_mass (m : Model W) (p : Event W) :
    mass m p + mass m (opposite p) = m.tickets.length := by
  have eq := split_mass m (fun _ => true) p
  unfold both at eq
  simpa [mass] using eq

/-! ## Uncertainty bounds for a finite list of premises -/

def Entails (ps : List (Event W)) (q : Event W) : Prop :=
  ∀ w, (∀ p ∈ ps, p w = true) → q w = true

/-- Sum of the counts against the individual premises. A ticket may count twice. -/
def errors (m : Model W) : List (Event W) → Nat
  | [] => 0
  | p :: ps => mass m (opposite p) + errors m ps

/-- Deductive validity forces the bound in the SEP presentation of Adams.
At each step, failure of q requires failure of p or of the material conditional. -/
theorem uncertainty_bound (m : Model W) {ps : List (Event W)} {q : Event W}
    (valid : Entails ps q) : mass m (opposite q) ≤ errors m ps := by
  induction ps generalizing q with
  | nil =>
    have all : ∀ w, q w = true := fun w => valid w (by simp)
    have h : mass m q = m.tickets.length := List.countP_eq_length.mpr (fun w _ => all w)
    have := total_mass m q
    rw [errors]
    omega
  | cons p ps ih =>
    have next : Entails ps (implies p q) := by
      intro w hw
      cases h : p w with
      | false => simp [implies, h]
      | true =>
        have hq : q w = true := valid w (by simpa [h] using hw)
        simp [implies, hq]
    have step : mass m (opposite q) ≤
        mass m (opposite p) + mass m (opposite (implies p q)) := by
      unfold mass opposite implies
      generalize m.tickets = xs
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons w xs hyp =>
        simp only [List.countP_cons]
        cases p w <;> cases q w <;> simp at hyp ⊢ <;> omega
    exact Nat.le_trans step (Nat.add_le_add_left (ih next) _)

/-- A single ticket at any countervaluation detects failure of validity. -/
theorem entails_iff_bound (ps : List (Event W)) (q : Event W) :
    Entails ps q ↔ ∀ m : Model W, mass m (opposite q) ≤ errors m ps := by
  refine ⟨fun h m => uncertainty_bound m h, ?_⟩
  intro bound w hw
  let m : Model W := ⟨[w], by simp⟩
  have zero : errors m ps = 0 := by
    clear bound
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.forall_mem_cons] at hw
      simp [errors, m, mass, opposite, hw.1, ih hw.2]
  have h := bound m
  rw [zero] at h
  cases eq : q w
  · simp [mass, opposite, m, eq] at h
  · rfl

/-- If the antecedent has probability at least 9/10 and the material
conditional at least 8/10, the consequent has probability at least 7/10. -/
theorem detachment (m : Model W) (p q : Event W)
    (hp : 9 * m.tickets.length ≤ 10 * mass m p)
    (hi : 8 * m.tickets.length ≤ 10 * mass m (implies p q)) :
    7 * m.tickets.length ≤ 10 * mass m q := by
  have valid : Entails [p, implies p q] q := by
    intro w hw
    simp [implies] at hw
    simpa [hw.1] using hw.2
  have h := uncertainty_bound m valid
  simp only [errors] at h
  have := total_mass m p
  have := total_mass m (implies p q)
  have := total_mass m q
  omega

/-- Seven tickets for p and q, two for p alone, one remaining ticket.
Only the value of q on the ticket without p is allowed to change. -/
def trial (last : Bool) : Model (Bool × Bool) :=
  ⟨List.replicate 7 (true, true) ++ [(true, false), (true, false), (false, last)],
    by simp⟩

theorem detachment_sharp :
    (∀ b, (trial b).tickets.length = 10 ∧ mass (trial b) Prod.fst = 9 ∧
      mass (trial b) (implies Prod.fst Prod.snd) = 8) ∧
    mass (trial false) Prod.snd = 7 ∧ mass (trial true) Prod.snd = 8 := by
  decide

/-! ## Learning from evidence -/

/-- H is more probable given E than it was before learning E. -/
def Confirms (m : Model W) (h e : Event W) : Prop :=
  0 < mass m e ∧ mass m h * mass m e < mass m (both e h) * m.tickets.length

/-- Compare the likelihoods of E under H and its complement. -/
def Favors (m : Model W) (h e : Event W) : Prop :=
  (0 < mass m h ∧ 0 < mass m (opposite h)) ∧
    mass m (both e (opposite h)) * mass m h < mass m (both e h) * mass m (opposite h)

/-- Two-hypothesis consequence of the ratio form of Bayes' theorem.
Strict improvement forces both hypotheses and the evidence to have
positive mass. We do not take a ratio to a possibly zero likelihood. -/
theorem confirmation_iff (m : Model W) (h e : Event W) :
    Confirms m h e ↔ Favors m h e := by
  have algebra : mass m h * mass m e < mass m (both e h) * m.tickets.length ↔
      mass m (both e (opposite h)) * mass m h < mass m (both e h) * mass m (opposite h) := by
    rw [← split_mass m e h, ← total_mass m h, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm (mass m h) (mass m (both e h)), Nat.add_lt_add_iff_left,
      Nat.mul_comm (mass m h)]
  rw [Confirms, algebra, Favors]
  have flip : both h e = both e h := funext fun _ => Bool.and_comm ..
  have bound := split_mass m h e
  rw [flip] at bound
  constructor
  · rintro ⟨_, lt⟩
    have pos := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt)
    have pos' := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
    exact ⟨by omega, lt⟩
  · rintro ⟨_, lt⟩
    have pos := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt)
    have := split_mass m e h
    exact ⟨by omega, lt⟩

/-- Exact conditional probability n/d. Both denominators must be positive. -/
def Given (m : Model W) (h e : Event W) (n d : Nat) : Prop :=
  0 < d ∧ 0 < mass m e ∧ d * mass m (both e h) = n * mass m e

namespace Urn

/-- A ticket records the chosen urn and two observations of a white ball.
The first coordinate is true for the urn with two white balls.
Our ticket counts and copy control adapt Suppes' two-draw example
in *Probabilistic Inference and the Concept of Total Evidence*, pp. 56–57. -/
abbrev World := Bool × Bool × Bool
def rich : Event World := Prod.fst
def firstWhite : Event World := fun w => w.2.1
def secondWhite : Event World := fun w => w.2.2

def balls (r : Bool) : List Bool := [true, r, false]

/-- One rich urn and three lean ones. Drawing with replacement gives
each ordered pair of ball positions the same weight conditional on the urn.
The copy setting instead records the first draw twice. -/
def experiment (copy : Bool) : Model World :=
  ⟨[true, false, false, false].flatMap fun r =>
    (balls r).flatMap fun a => (balls r).map fun b => (r, a, if copy then a else b),
    by cases copy <;> decide⟩

theorem first_draw :
    ∀ b, (experiment b).tickets.length = 36 ∧ mass (experiment b) rich = 9 ∧
      Given (experiment b) firstWhite rich 2 3 ∧
      Given (experiment b) firstWhite (opposite rich) 1 3 ∧
      Confirms (experiment b) rich firstWhite ∧ Given (experiment b) rich firstWhite 2 5 := by
  unfold Confirms Given
  decide

/-- Even the conditional frequencies of each observation taken separately
agree. It matters whether the second record is a fresh draw. -/
theorem fresh_or_copy :
    (∀ b, Given (experiment b) secondWhite rich 2 3 ∧
      Given (experiment b) secondWhite (opposite rich) 1 3) ∧
    Given (experiment false) rich (both firstWhite secondWhite) 4 7 ∧
    Given (experiment true) rich (both firstWhite secondWhite) 2 5 := by
  unfold Given
  decide

end Urn
end Philosophy.Logic.Studies.Probability
end
