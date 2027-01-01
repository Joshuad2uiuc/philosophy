module

public import Init

/-!
# What does an epsilon term choose?

Avigad and Zach, SEP *The Epsilon Calculus*, §2, distinguish Hilbert's
earlier dual convention from the witness convention used by Ackermann.
Here predicates are Boolean tests. A choice function returns an object
even for the empty extension. Only a successful test somewhere obliges it
to pick a witness.

Compare Richard Zach, *Semantics and Proof Theory of the Epsilon Calculus*,
Definitions 18 and 37–38. Our labels stand for distinct descriptions at
fixed parameters. We reason about their denotations and leave the syntax
and substitution theory of general epsilon terms open.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Epsilon

universe u v
variable {α : Type u} {ι : Type v}

/-- Hilbert's critical formula in its witness convention. -/
def Critical (pick : (α → Bool) → α) : Prop :=
  ∀ (p : α → Bool) (x : α), p x = true → p (pick p) = true

/-- Totality already implies that the domain is inhabited. -/
structure Choice (α : Type u) where
  pick : (α → Bool) → α
  critical : Critical pick

/-! ## Quantifiers as tests of a single object -/

/-- The critical formula is exactly what makes both reductions correct.
For a universal claim, ask for a counterexample and test it positively. -/
theorem quantifier_tests (pick : (α → Bool) → α) :
    Critical pick ↔
      (∀ p : α → Bool, p (pick p) = true ↔ ∃ x, p x = true) ∧
      (∀ p : α → Bool, p (pick (fun x => !p x)) = true ↔ ∀ x, p x = true) := by
  constructor
  · intro c
    constructor
    · exact fun p => ⟨fun h => ⟨pick p, h⟩, fun ⟨x, h⟩ => c p x h⟩
    · intro p
      refine ⟨?_, fun h => h _⟩
      intro yes x
      cases hx : p x with
      | true => rfl
      | false =>
        have no := c (fun y => !p y) x (by
          rw [hx]
          rfl)
        rw [yes] at no
        contradiction
  · exact fun h p x hx => (h.1 p).mpr ⟨x, hx⟩

/-- On a two-object domain try the preferred object, then the other.
If both fail, the result is still an object. -/
def first (preferred : Bool) : Choice Bool where
  pick p := if p preferred then preferred else !preferred
  critical := by
    intro p x hx
    change p (if p preferred then preferred else !preferred) = true
    split
    · assumption
    · cases preferred <;> cases x <;> first | exact hx | contradiction

/-- A constant default is total but can miss both a witness for one
question and a counterexample to another. -/
theorem missed_object :
    let fixed := fun _ : Bool → Bool => false
    ¬Critical fixed ∧
    (∃ x, id x = true) ∧ id (fixed id) = false ∧
    Bool.not (fixed (fun x => !Bool.not x)) = true ∧ ¬∀ x, Bool.not x = true := by
  intro fixed
  exact ⟨fun h => Bool.noConfusion (h id true rfl), ⟨true, rfl⟩, rfl, rfl,
    fun h => Bool.noConfusion (h true)⟩

/-! ## Equal extensions and independent descriptions -/

/-- Each label has a choice function. Extensionality across labels is
an additional requirement on this family. -/
def Extensional (c : ι → Choice α) : Prop :=
  ∀ i j p q, (∀ x, p x = q x) → (c i).pick p = (c j).pick q

/-- Sharing a single policy suffices. Two different priorities select
opposite objects from the same nonempty extension, despite each obeying
the critical formula. They can also disagree on the empty extension. -/
theorem description_labels :
    (∀ {α : Type u} {ι : Type v} (c : Choice α), Extensional (fun _ : ι => c)) ∧
    ¬Extensional first ∧
    (first false).pick (fun _ => false) ≠ (first true).pick (fun _ => false) := by
  refine ⟨fun {_} {_} c _ _ _ _ h => congrArg c.pick (funext h), ?_, by decide⟩
  intro ext
  exact Bool.noConfusion
    (ext false true (fun _ => true) (fun _ => true) (fun _ => rfl))

/-- Alter a policy only by giving one object first refusal. -/
def prefer (c : Choice α) (x : α) : Choice α where
  pick p := if p x then x else c.pick p
  critical := by
    intro p y good
    change p (if p x then x else c.pick p) = true
    split
    · assumption
    · exact c.critical p y good

theorem prefer_hit (c : Choice α) {x : α} {p : α → Bool} (hx : p x = true) :
    (prefer c x).pick p = x := by
  change (if p x then x else c.pick p) = x
  exact ite_eq_left hx

/-- For a nonempty extension, agreement even across arbitrary policies
characterizes uniqueness. One initial policy supplies a fallback. -/
theorem forced_agreement (base : Choice α) (p : α → Bool) (exists_hit : ∃ x, p x = true) :
    (∀ c d : Choice α, c.pick p = d.pick p) ↔
      ∀ x y, p x = true → p y = true → x = y := by
  constructor
  · intro agree x y hx hy
    exact (prefer_hit base hx).symm.trans
      ((agree (prefer base x) (prefer base y)).trans (prefer_hit base hy))
  · obtain ⟨x, hx⟩ := exists_hit
    exact fun unique c d => unique _ _ (c.critical p x hx) (d.critical p x hx)

/-! ## Every reader who borrowed a book read it

Compare Klaus von Heusinger, *Definite Descriptions and Choice Functions*,
example (32), and Avigad and Zach §7. We change the story and test one
precise restriction. A single choice function sees the set of books each
reader borrowed. It has no other input identifying the reader.
-/

/-- The antecedent guards readers who borrowed nothing. -/
def selected (c : Choice α) (borrowed : ι → α → Bool) (read : ι → α → Prop) : Prop :=
  ∀ i, (∃ x, borrowed i x = true) → read i (c.pick (borrowed i))

/-- Requiring the sentence for every choice function gives the strong
reading. Any particular borrowed book can be made the preferred one. -/
theorem all_choices (base : Choice α) (borrowed : ι → α → Bool) (read : ι → α → Prop) :
    (∀ c : Choice α, selected c borrowed read) ↔
      (∀ i x, borrowed i x = true → read i x) := by
  constructor
  · intro all i x hx
    have h := all (prefer base x) i ⟨x, hx⟩
    rw [prefer_hit base hx] at h
    exact h
  · rintro strong c i ⟨x, hx⟩
    exact strong i _ (c.critical _ x hx)

/-- Both readers borrowed both books. Each read a different one.
They each have a witness, but no single extensional policy works for both. -/
theorem opposite_readers :
    let borrowed := fun (_ _ : Bool) => true
    let read := fun i x : Bool => i = x
    (∀ i, ∃ x, borrowed i x = true ∧ read i x) ∧
    ¬∃ c : Choice Bool, selected c borrowed read := by
  intro borrowed read
  refine ⟨fun i => ⟨i, rfl, rfl⟩, ?_⟩
  rintro ⟨c, h⟩
  have left : false = c.pick (fun _ => true) := h false ⟨false, rfl⟩
  have right : true = c.pick (fun _ => true) := h true ⟨true, rfl⟩
  exact Bool.noConfusion (left.trans right.symm)

end Philosophy.Logic.Studies.Epsilon
