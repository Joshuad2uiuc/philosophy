module

public import Std

/-!
# Two yes-or-no tests in a plane

This six-element orthomodular lattice models two orthogonal pairs of
polarization directions. Think of horizontal and vertical, then the two
diagonals. Distinct lines intersect at zero and span the plane. We take
these incidence rules as definitions and prove the lattice laws. The
model retains four lines, zero and the plane. It does not construct a
Hilbert space, calculate probabilities or describe an apparatus.

Alexander Wilce, SEP, “Quantum Logic and Probability Theory”, §1.2 and
Lemma 1.1 motivate the comparison with a common Boolean block, §3.2 the
assignment of one outcome per test, and §5.1 the Sasaki projection.
Compare Birkhoff and von Neumann, *The Logic of Quantum Mechanics*
(1936), §10, on distributivity. The polarization examples and finite
proofs below are our illustrations.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Quantum

inductive Basis where
  | straight
  | diagonal
  deriving DecidableEq, Repr

inductive Event where
  | zero
  | ray (basis : Basis) (side : Bool)
  | plane
  deriving DecidableEq, Repr

open Event Basis

abbrev horizontal := ray straight false
abbrev vertical := ray straight true
abbrev rising := ray diagonal false
abbrev falling := ray diagonal true

/-- Exhaust the model by eliminating both constructors of each ray index.
This decision procedure stays local to the proofs below. -/
local instance (P : Event → Prop) [DecidablePred P] : Decidable (∀ p, P p) :=
  decidable_of_iff
    (P zero ∧ P horizontal ∧ P vertical ∧ P rising ∧ P falling ∧ P plane) (by
      constructor
      · rintro ⟨z, h, v, r, f, a⟩ (_ | ⟨b, i⟩ | _)
        · exact z
        · cases b <;> cases i <;> assumption
        · exact a
      · exact fun e => ⟨e _, e _, e _, e _, e _, e _⟩)

/-- Inclusion is the semantic consequence relation for single events. -/
abbrev Below (p q : Event) : Prop := p = zero ∨ q = plane ∨ p = q

def meet (p q : Event) : Event :=
  if p = plane then q else if q = plane ∨ p = q then p else zero

def join (p q : Event) : Event :=
  if p = zero then q else if q = zero ∨ p = q then p else plane

def orth : Event → Event
  | zero => plane
  | plane => zero
  | ray b i => ray b (!i)

theorem order :
    (∀ p, Below zero p ∧ Below p plane ∧ Below p p) ∧
    (∀ p q, Below p q → Below q p → p = q) ∧
    (∀ p q r, Below p q → Below q r → Below p r) := by decide

theorem below_meet (p q r : Event) :
    Below p (meet q r) ↔ Below p q ∧ Below p r := by decide +revert

theorem join_below (p q r : Event) :
    Below (join p q) r ↔ Below p r ∧ Below q r := by decide +revert

theorem complement (p : Event) :
    orth (orth p) = p ∧ meet p (orth p) = zero ∧ join p (orth p) = plane := by
  decide +revert

theorem reverse_order (p q : Event) : Below p q ↔ Below (orth q) (orth p) := by
  decide +revert

theorem orthomodular (p q : Event) :
    Below p q → join p (meet (orth p) q) = q := by decide +revert

/-- Both bounds occur in each block. A ray belongs to its own test. -/
def inside (b : Basis) : Event → Bool
  | ray c _ => b == c
  | _ => true

abbrev Compatible (p q : Event) : Prop :=
  (inside straight p ∧ inside straight q) ∨
  (inside diagonal p ∧ inside diagonal q)

theorem distribute (b : Basis) (p q r : Event) :
    inside b p → inside b q → inside b r →
      meet p (join q r) = join (meet p q) (meet p r) := by
  cases b <;> decide +revert

/-- Splitting p into its q and orthogonal-to-q parts recovers p exactly
when the two events belong to a single block. -/
theorem split_iff (p q : Event) :
    join (meet p q) (meet p (orth q)) = p ↔ Compatible p q := by
  decide +revert

/-- Splitting a horizontal ray along the two straight outcomes recovers
it. Splitting along the two diagonals loses it, despite the same join. -/
theorem horizontal_split :
    join (meet horizontal horizontal) (meet horizontal vertical) = horizontal ∧
    meet horizontal (join rising falling) = horizontal ∧
    join (meet horizontal rising) (meet horizontal falling) = zero ∧
    meet horizontal (join rising falling) ≠
      join (meet horizontal rising) (meet horizontal falling) := by decide

/-- Sasaki projection of a prior event q after confirming p. Zero
denotes an impossible confirmation. -/
def condition (p q : Event) : Event := meet (join q (orth p)) p

theorem condition_eq_meet_iff (p q : Event) :
    condition p q = meet p q ↔ Compatible p q := by decide +revert

/-- For an initial ray only its orthogonal ray is impossible. -/
theorem condition_ray (a b : Basis) (i j : Bool) :
    condition (ray a i) (ray b j) =
      if ray b j = orth (ray a i) then zero else ray a i := by
  cases a <;> cases b <;> cases i <;> cases j <;> decide

/-- Successive confirmations can depend on their order. Although the
two rays have zero intersection, either can be the final ray. -/
theorem filter_order :
    meet horizontal rising = zero ∧
    condition rising horizontal = rising ∧ condition horizontal rising = horizontal ∧
    condition rising horizontal ≠ condition horizontal rising ∧
    condition vertical horizontal = zero := by decide

/-- A choice of one outcome from each test defines a single Boolean
assignment on all six events. -/
def pick (s d : Bool) : Event → Bool
  | zero => false
  | plane => true
  | ray straight i => s == i
  | ray diagonal i => d == i

def LocalTruth (v : Event → Bool) : Prop :=
  v zero = false ∧ v plane = true ∧
  (∀ p, v (orth p) = !v p) ∧
  ∀ p q, Compatible p q →
    v (meet p q) = (v p && v q) ∧ v (join p q) = (v p || v q)

theorem local_truth (s d : Bool) : LocalTruth (pick s d) := by
  unfold LocalTruth
  cases s <;> cases d <;> decide

/-- Try extending the meet rule to all pairs. The selected straight
outcome and selected diagonal outcome would make zero true. -/
theorem crossed_pair (v : Event → Bool) (h : LocalTruth v) :
    ∃ s d, v (ray straight s) = true ∧ v (ray diagonal d) = true ∧
      v (meet (ray straight s) (ray diagonal d)) = false := by
  have one (b : Basis) : ∃ i, v (ray b i) = true := by
    cases e : v (ray b false) with
    | true => exact ⟨false, e⟩
    | false =>
      refine ⟨true, ?_⟩
      exact (h.2.2.1 (ray b false)).trans (by rw [e]; rfl)
  obtain ⟨s, hs⟩ := one straight
  obtain ⟨d, hd⟩ := one diagonal
  refine ⟨s, d, hs, hd, ?_⟩
  cases s <;> cases d <;> exact h.1

/-- One Boolean choice per basis works locally. Demanding a Boolean
meet for *every* pair of events is stronger. This obstruction does not
rule out the assignments usually tested by Kochen–Specker arguments. -/
theorem outcome_choices :
    LocalTruth (pick false false) ∧
    ¬∃ v, LocalTruth v ∧ ∀ p q, v (meet p q) = (v p && v q) := by
  refine ⟨local_truth _ _, ?_⟩
  rintro ⟨v, h, all⟩
  obtain ⟨s, d, hs, hd, empty⟩ := crossed_pair v h
  rw [all, hs, hd] at empty
  contradiction

end Philosophy.Logic.Studies.Quantum
end
