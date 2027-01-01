module

public import Std

/-!
# Indeterminacy from precisifications and from branching time

Both constructions first evaluate a whole formula at each admissible
alternative. The alternatives vary the extension of a vague predicate in
one case and the continuation of a shared past in the other. Compare
composing three-valued atomic verdicts, or moving the quantifier over
histories inside the temporal operator.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Indeterminacy

/-- At least one alternative must be live to prevent vacuous agreement. -/
structure Alternatives (S : Type) where
  admits : S → Prop
  witness : ∃ s, admits s

variable {S : Type}

def Supertrue (A : Alternatives S) (p : S → Bool) : Prop :=
  ∀ s, A.admits s → p s = true

def Superfalse (A : Alternatives S) (p : S → Bool) : Prop :=
  ∀ s, A.admits s → p s = false

def Unsettled (A : Alternatives S) (p : S → Bool) : Prop :=
  ¬ Supertrue A p ∧ ¬ Superfalse A p

theorem supertrue_excludes_superfalse {A : Alternatives S} {p : S → Bool}
    (ht : Supertrue A p) : ¬ Superfalse A p := by
  obtain ⟨s, hs⟩ := A.witness
  exact fun hf => Bool.noConfusion ((ht s hs).symm.trans (hf s hs))

theorem unsettled_of_split {A : Alternatives S} {p : S → Bool} {i j : S}
    (hi : A.admits i) (hj : A.admits j) (yes : p i = true) (no : p j = false) :
    Unsettled A p :=
  ⟨fun h => Bool.noConfusion ((h j hj).symm.trans no),
   fun h => Bool.noConfusion (yes.symm.trans (h i hi))⟩

namespace Vague

/-- A size counts as large from the cutoff onwards. -/
inductive Formula where
  | large (size : Nat)
  | neg (p : Formula)
  | disj (p q : Formula)

open Formula

def implies (p q : Formula) := disj (neg p) q

def precise (c : Nat) : Formula → Bool
  | large n => decide (c ≤ n)
  | neg p => !(precise c p)
  | disj p q => precise c p || precise c q

/-- The same cutoff governs every occurrence, including other sizes. -/
structure Band where
  low : Nat
  high : Nat
  ordered : low ≤ high

def Band.cuts (b : Band) : Alternatives Nat :=
  ⟨fun c => b.low ≤ c ∧ c ≤ b.high, ⟨b.low, Nat.le_refl _, b.ordered⟩⟩

def Holds (b : Band) (p : Formula) := Supertrue b.cuts (fun c => precise c p)

inductive Grade where
  | yes | gap | no
  deriving DecidableEq

def Grade.negate : Grade → Grade
  | .yes => .no
  | .gap => .gap
  | .no => .yes

def Grade.join : Grade → Grade → Grade
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .gap

/-- Strong Kleene evaluation, starting with agreement on atomic claims. -/
def kleene (b : Band) : Formula → Grade
  | large n => if b.high ≤ n then .yes else if n < b.low then .no else .gap
  | neg p => (kleene b p).negate
  | disj p q => (kleene b p).join (kleene b q)

theorem atomic_agreement (b : Band) (n : Nat) :
    (kleene b (large n) = .yes ↔ Holds b (large n)) ∧
    (kleene b (large n) = .no ↔ Holds b (neg (large n))) := by
  have order := b.ordered
  simp [Holds, Supertrue, Band.cuts, precise, kleene]
  constructor
  · constructor
    · intro h c hc hd
      split at h <;> simp_all <;> omega
    · intro h
      intro lt
      exact False.elim ((Nat.not_le.mpr lt) (h b.high order (Nat.le_refl _)))
  · constructor
    · intro h c hc hd
      split at h <;> simp_all <;> omega
    · intro h
      have small := h b.low (Nat.le_refl _) order
      simp [small, show ¬ b.high ≤ n by omega]

/-- Truth of a classical disjunction can outlast determinacy of either side. -/
theorem borderline_excluded_middle (b : Band) (n : Nat)
    (lo : b.low ≤ n) (hi : n < b.high) :
    Holds b (disj (large n) (neg (large n))) ∧
    ¬ Holds b (large n) ∧ ¬ Holds b (neg (large n)) ∧
    kleene b (disj (large n) (neg (large n))) = .gap := by
  have gap : kleene b (large n) = .gap := by
    simp [kleene, Nat.not_le.mpr hi, Nat.not_lt.mpr lo]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c _
    simp [precise]
  · rw [← (atomic_agreement b n).1, gap]
    decide
  · rw [← (atomic_agreement b n).2, gap]
    decide
  · change Grade.join (kleene b (large n)) (kleene b (large n)).negate = .gap
    rw [gap]
    rfl

theorem larger_preserves_largeness (b : Band) {m n : Nat} (h : m ≤ n) :
    Holds b (implies (large m) (large n)) := by
  intro c _
  simp [implies, precise]
  omega

def sample : Band := ⟨2, 4, by decide⟩

/-- Sizes two and three are both borderline. A cutoff of three separates them. -/
theorem direction_matters :
    Holds sample (implies (large 2) (large 3)) ∧
    ¬ Holds sample (implies (large 3) (large 2)) ∧
    kleene sample (implies (large 2) (large 3)) = .gap ∧
    kleene sample (implies (large 3) (large 2)) = .gap := by
  refine ⟨larger_preserves_largeness _ (by decide), ?_, rfl, rfl⟩
  intro allCuts
  have bad := allCuts 3 ⟨by decide, by decide⟩
  contradiction

/-- A transition between adjacent sizes is expressible at the metalanguage level. -/
def Transition (c n : Nat) : Prop :=
  precise c (large n) = false ∧ precise c (large (n + 1)) = true

theorem boundary_without_uniform_witness (b : Band) (positive : 0 < b.low)
    (spread : b.low < b.high) :
    (∀ c, b.cuts.admits c → ∃ n, Transition c n) ∧
    ¬ ∃ n, ∀ c, b.cuts.admits c → Transition c n := by
  constructor
  · intro c hc
    refine ⟨c - 1, ?_⟩
    simp [Band.cuts] at hc
    simp [Transition, precise]
    omega
  · rintro ⟨n, h⟩
    have left := h b.low ⟨Nat.le_refl _, b.ordered⟩
    have right := h b.high ⟨b.ordered, Nat.le_refl _⟩
    simp [Transition, precise] at left right
    omega

end Vague

namespace Time

/-- In this full binary tree, bit t records a battle on day t + 1.
Day zero is peaceful. A moment is represented by a history and a day. -/
abbrev History := Nat → Bool

def through (h : History) (t : Nat) : Alternatives History :=
  ⟨fun k => ∀ i, i < t → k i = h i, ⟨h, fun _ _ => rfl⟩⟩

def event (h : History) : Nat → Bool
  | 0 => false
  | t + 1 => h t

theorem shared_present {h k : History} {t : Nat} (same : (through h t).admits k) :
    event k t = event h t := by
  cases t with
  | zero => rfl
  | succ i => exact same i (Nat.lt_succ_self i)

inductive Formula where
  | battle
  | neg (p : Formula)
  | disj (p q : Formula)
  | tomorrow (p : Formula)
  | yesterday (p : Formula)

open Formula

/-- Ockhamist evaluation keeps the history fixed through both tense shifts. -/
def historical : Formula → History → Nat → Bool
  | battle, h, t => event h t
  | neg p, h, t => !(historical p h t)
  | disj p q, h, t => historical p h t || historical q h t
  | tomorrow p, h, t => historical p h (t + 1)
  | yesterday _, _, 0 => false
  | yesterday p, h, t + 1 => historical p h t

def Settled (p : Formula) (h : History) (t : Nat) :=
  Supertrue (through h t) (fun k => historical p k t)

/-- The Peircean clause checks every continuation at the point of prediction. -/
def Peircean : Formula → History → Nat → Prop
  | battle, h, t => event h t = true
  | neg p, h, t => ¬ Peircean p h t
  | disj p q, h, t => Peircean p h t ∨ Peircean q h t
  | tomorrow p, h, t => ∀ k, (through h t).admits k → Peircean p k (t + 1)
  | yesterday _, _, 0 => False
  | yesterday p, h, t + 1 => Peircean p h t

/-- Change tomorrow's outcome while retaining the whole prefix through today. -/
def branch (h : History) (t : Nat) (outcome : Bool) : History :=
  fun i => if i = t then outcome else h i

theorem branch_through (h : History) (t : Nat) (outcome : Bool) :
    (through h t).admits (branch h t outcome) := by
  intro i lt
  simp [branch, Nat.ne_of_lt lt]

theorem open_tomorrow (h : History) (t : Nat) :
    historical (tomorrow battle) (branch h t true) t = true ∧
    historical (tomorrow battle) (branch h t false) t = false ∧
    Unsettled (through h t) (fun k => historical (tomorrow battle) k t) := by
  have outcome (b : Bool) : historical (tomorrow battle) (branch h t b) t = b := by
    simp [historical, event, branch]
  exact ⟨outcome true, outcome false,
    unsettled_of_split (branch_through h t true) (branch_through h t false)
      (outcome true) (outcome false)⟩

theorem no_inevitable_battle (h : History) (t : Nat) :
    ¬ Peircean (tomorrow battle) h t := by
  intro allBranches
  have bad := allBranches (branch h t false) (branch_through h t false)
  simp [Peircean, event, branch] at bad

/-- Separate tomorrow operators and a shared one differ on the Peircean reading. -/
theorem future_disjunction (h : History) (t : Nat) :
    Settled (disj (tomorrow battle) (tomorrow (neg battle))) h t ∧
    ¬ Peircean (disj (tomorrow battle) (tomorrow (neg battle))) h t ∧
    Peircean (tomorrow (disj battle (neg battle))) h t := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    simp [historical]
  · rintro (yes | no)
    · exact no_inevitable_battle h t yes
    · have bad := no (branch h t true) (branch_through h t true)
      simp [Peircean, event, branch] at bad
  · intro k _
    simp [Peircean, event]

/-- Yesterday's prediction is evaluated on today's surviving histories.
The Peircean version must recheck alternatives through yesterday. -/
theorem retrospective (h : History) (t : Nat) :
    (Settled (yesterday (tomorrow battle)) h (t + 1) ↔ h t = true) ∧
    ¬ Peircean (yesterday (tomorrow battle)) h (t + 1) := by
  refine ⟨⟨?_, ?_⟩, no_inevitable_battle h t⟩
  · exact fun allBranches => allBranches h (fun _ _ => rfl)
  · intro occurred k throughToday
    exact (throughToday t (Nat.lt_succ_self _)).trans occurred

end Time

end Philosophy.Logic.Studies.Indeterminacy
