module

public import Init

/-!
# Plural witnesses and generalized quantifiers

The Geach–Kaplan example follows Linnebo's regimentation in the SEP entry
on plural quantification. The determiner examples use Westerståhl's
conservativity, symmetry and monotonicity tests. The roster is explicit
where numerical comparison requires a finite population.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Plurality

universe u

namespace Critics

variable {α : Type u}

/-- A plural witness has at least one member. The model ranges over all
such predicates on individuals, including singleton predicates. -/
def SomePlural (P : (α → Prop) → Prop) : Prop :=
  ∃ members, (∃ x, members x) ∧ P members

/-- Every member is a critic and every object of their admiration is
a different member. No positive act of admiration is required here. -/
def Closed (critic : α → Prop) (admires : α → α → Prop) (members : α → Prop) : Prop :=
  ∀ x, members x → critic x ∧ ∀ y, admires x y → members y ∧ x ≠ y

/-- Follow any finite chain of admiration, including the empty chain. -/
inductive Reached (admires : α → α → Prop) (x : α) : α → Prop
  | start : Reached admires x x
  | step {y z} : Reached admires x y → admires y z → Reached admires x z

/-- A single member generates the least group forced by the closure clause.
This external reachability test makes no first-order definability claim. -/
theorem closed_iff_reachable (critic : α → Prop) (admires : α → α → Prop) :
    SomePlural (Closed critic admires) ↔
    ∃ x, ∀ y, Reached admires x y → critic y ∧ ¬admires y y := by
  constructor
  · rintro ⟨members, ⟨x, hx⟩, h⟩
    refine ⟨x, fun y path => ?_⟩
    have hy : members y := by
      induction path with
      | start => exact hx
      | step _ arrow ih => exact ((h _ ih).2 _ arrow).1
    exact ⟨(h y hy).1, fun self => ((h y hy).2 y self).2 rfl⟩
  · rintro ⟨x, safe⟩
    refine ⟨Reached admires x, ⟨x, .start⟩, fun y hy => ⟨(safe y hy).1, ?_⟩⟩
    intro z edge
    exact ⟨.step hy edge, fun eq => (safe y hy).2 (eq ▸ edge)⟩

/-- The first critic admires only another critic. That critic admires
an outsider. Restricting the targets to critics suppresses the second
arrow and changes the answer. -/
theorem outsider_two_steps :
    let critic := fun x : Nat => x < 2
    let admires := fun x y : Nat => y = x + 1
    (∃ x, critic x ∧ ∀ y, admires x y → critic y ∧ x ≠ y) ∧
    SomePlural (Closed critic (fun x y => critic y ∧ admires x y)) ∧
    ¬SomePlural (Closed critic admires) := by
  dsimp
  refine ⟨⟨0, by decide, ?_⟩, ?_, ?_⟩
  · intro y hy
    subst y
    decide
  · refine ⟨fun i => i < 2, ⟨0, by decide⟩, fun x hx => ⟨hx, ?_⟩⟩
    rintro y ⟨hy, rfl⟩
    exact ⟨hy, Nat.ne_of_lt (Nat.lt_succ_self x)⟩
  · intro group
    obtain ⟨x, safe⟩ := (closed_iff_reachable ..).mp group
    have p := (safe (x + 2) (.step (.step .start rfl) rfl)).1
    exact Nat.not_lt_of_ge (Nat.le_add_left 2 x) p

/-- Strengthening the sentence by requiring everyone to admire someone
removes a witness admitted by the original universal condition. -/
def Active (admires : α → α → Prop) (members : α → Prop) : Prop :=
  ∀ x, members x → ∃ y, admires x y

theorem silent_critic :
    let critic := fun x : Bool => x = false
    let admires := fun _ _ : Bool => False
    SomePlural (Closed critic admires) ∧
    ¬SomePlural (fun xs => Closed critic admires xs ∧ Active admires xs) := by
  refine ⟨⟨fun x => x = false, ⟨false, rfl⟩, fun _ h => ⟨h, fun _ a => a.elim⟩⟩, ?_⟩
  rintro ⟨xs, ⟨x, h⟩, _, active⟩
  obtain ⟨_, impossible⟩ := active x h
  exact impossible

end Critics

namespace Determiner

variable {α : Type u}

/-- A local type ⟨1,1⟩ quantifier relates two extensions on one domain.
Membership is decidable for the represented extensions. -/
abbrev Quantifier (α : Type u) := (α → Bool) → (α → Bool) → Prop

def meet (A B : α → Bool) : α → Bool := fun i => A i && B i

def Conservative (Q : Quantifier α) : Prop :=
  ∀ A B, Q A B ↔ Q A (meet A B)

def Symmetric (Q : Quantifier α) : Prop :=
  ∀ A B, Q A B ↔ Q B A

def Intersective (Q : Quantifier α) : Prop :=
  ∀ A B C D, meet A B = meet C D → (Q A B ↔ Q C D)

/-- A local version of Fact 7 in Westerståhl's SEP entry. -/
theorem symmetry_iff_intersection {Q : Quantifier α} (c : Conservative Q) :
    Symmetric Q ↔ Intersective Q := by
  constructor
  · intro s
    have reduce (A B : α → Bool) : Q A B ↔ Q (meet A B) (meet A B) := by
      have eq : meet (meet A B) A = meet A B := by
        funext i
        unfold meet
        cases A i <;> cases B i <;> rfl
      exact (c A B).trans ((s A _).trans ((c _ A).trans (by rw [eq])))
    intro A B C D h
    exact (reduce A B).trans (by rw [h]; exact (reduce C D).symm)
  · intro i A B
    exact i A B B A (funext fun x => Bool.and_comm (A x) (B x))

/-- Equality of extensions is symmetric. Equal empty sets and an empty set
paired with the full domain show why the conservativity hypothesis matters. -/
theorem symmetric_without_conservativity :
    let Q : Quantifier Bool := fun A B => A = B
    Symmetric Q ∧ ¬Conservative Q ∧ ¬Intersective Q := by
  let empty := fun _ : Bool => false
  let full := fun _ : Bool => true
  have neq : empty ≠ full := fun e => Bool.false_ne_true (congrFun e false)
  exact ⟨fun _ _ => eq_comm, fun c => neq ((c empty full).mpr rfl),
    fun i => neq ((i empty full empty empty rfl).mpr rfl)⟩

/-- Each individual on the roster gets one vote. -/
structure Roster (α : Type u) where
  people : List α
  unique : people.Nodup

def most (r : Roster α) : Quantifier α := fun A B =>
  r.people.countP (fun x => A x && !B x) < r.people.countP (meet A B)

def Included (A B : α → Bool) : Prop :=
  ∀ i, A i = true → B i = true

theorem count_mono {A B : α → Bool} (sub : Included A B) (xs : List α) :
    xs.countP A ≤ xs.countP B := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons]
    apply Nat.add_le_add ih
    cases h : A x with
    | false => exact Nat.zero_le _
    | true => rw [sub x h]; exact Nat.le_refl _

theorem most_conservative (r : Roster α) : Conservative (most r) := by
  intro A B
  have pos : meet A (meet A B) = meet A B := by
    funext i
    unfold meet
    cases A i <;> rfl
  have neg : (fun i => A i && !meet A B i) = (fun i => A i && !B i) := by
    funext i
    unfold meet
    cases A i <;> rfl
  unfold most
  rw [pos, neg]

/-- Broadening the scope can only move voters from the negative side
to the positive side. The comparison stays strict. -/
theorem most_right_increasing (r : Roster α) {A B C : α → Bool}
    (sub : Included B C) (h : most r A B) : most r A C := by
  have yes : Included (meet A B) (meet A C) := by
    intro x t
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp t
    exact (Bool.and_eq_true _ _).mpr ⟨a, sub x b⟩
  have no : Included (fun i => A i && !C i) (fun i => A i && !B i) := by
    intro x t
    obtain ⟨a, nc⟩ := Bool.and_eq_true _ _ |>.mp t
    cases b : B x
    · exact (Bool.and_eq_true _ _).mpr ⟨a, by rw [b]; rfl⟩
    · rw [sub x b] at nc
      exact (Bool.false_ne_true nc).elim
  exact Nat.lt_of_le_of_lt (count_mono no r.people)
    (Nat.lt_of_lt_of_le h (count_mono yes r.people))

/-- People 0 and 1 support a motion. Ask successively about 0 alone,
0 and 2 together, then all three. The middle electorate ties. -/
theorem most_restrictor_reversal :
    let r : Roster Nat := ⟨[0, 1, 2], by decide⟩
    let supporters := fun i : Nat => decide (i < 2)
    let small := fun i : Nat => i == 0
    let middle := fun i : Nat => i == 0 || i == 2
    let large := fun i : Nat => decide (i < 3)
    Included small middle ∧ Included middle large ∧
    most r small supporters ∧ ¬most r middle supporters ∧ most r large supporters ∧
    ¬most r supporters small := by
  unfold most
  refine ⟨fun i h => ?_, fun i h => ?_, by decide, by decide, by decide, by decide⟩
  · exact (Bool.or_eq_true _ _).mpr (.inl h)
  · rcases (Bool.or_eq_true _ _).mp h with h | h
    · rw [beq_iff_eq.mp h]; rfl
    · rw [beq_iff_eq.mp h]; rfl

end Determiner
end Philosophy.Logic.Studies.Plurality
end
