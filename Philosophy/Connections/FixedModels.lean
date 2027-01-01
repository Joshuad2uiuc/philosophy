module

public import Philosophy.Foundation.Context
public import Philosophy.Connections.Reasons

/-!
# When can one reuse ordinary consequence?

Keep one interpretation of every formula and one background of premises.
Translate each additional premise separately. For a finite list of premises and
one conclusion, membership and composition characterize exactly when Foundation's
model consequence can do this. This adapts the familiar closure-system construction
(compare R. Wójcicki, *Lectures on Propositional Calculi*, §§3.2–3.3). The
canonical models simply record the conclusions of a finite seed. No compositional
truth clauses for the connectives are claimed.

We then test two material bases for the same NMMS rules. One comes from persistent
incompatibilities. The second is Hlobil's base T. The difference is already visible
on atomic, single-conclusion judgments. Context-sensitive encodings or translations
of whole sequents fall outside the negative result.
-/

@[expose] public section
namespace Philosophy.Connections.FixedModels

open Philosophy.Foundation
open FFL.Semantics

abbrev Inference (A : Type*) := List A → A → Prop

variable {A F : Type*} {R : Inference A}

/-- Composition permits replacing a finite list of premises by grounds for each. -/
structure Closed (R : Inference A) : Prop where
  premise : ∀ xs a, a ∈ xs → R xs a
  compose : ∀ xs ys b, (∀ a ∈ ys, R xs a) → R ys b → R xs b

theorem Closed.weaken (c : Closed R) {xs ys : List A} {a : A}
    (sub : ∀ x ∈ xs, x ∈ ys) (h : R xs a) : R ys a :=
  c.compose ys xs a (fun x hx => c.premise ys x (sub x hx)) h

/-- Both sides use the same translation and the background stays fixed. -/
def translate (background : Set F) (f : A → F) (xs : List A) : Context F :=
  ⟨background, {p | ∃ a ∈ xs, f a = p}⟩

variable (M : Type*) [FFL.Semantics M F]

def Represents (R : Inference A) (background : Set F) (f : A → F) : Prop :=
  ∀ xs a, R xs a ↔ Consequence M (translate background f xs).premises (f a)

theorem necessary {background : Set F} {f : A → F}
    (h : Represents M R background f) : Closed R := by
  constructor
  · intro xs a member
    exact (h xs a).mpr (consequence_iff.mpr fun {_} m =>
      m.models_set (.inr ⟨a, member, rfl⟩))
  intro xs ys b each step
  apply (h xs b).mpr
  apply consequence_iff.mpr
  intro w holds
  apply consequence_iff.mp ((h ys b).mp step) (𝓜 := w)
  constructor
  rintro p (shared | ⟨a,mem,rfl⟩)
  · exact holds.models_set (.inl shared)
  exact consequence_iff.mp ((h xs a).mp (each a mem)) holds

structure World (R : Inference A) where
  seed : List A

instance : FFL.Semantics (World R) A := ⟨fun w => R w.seed⟩

theorem canonical_iff :
    Represents (World R) R ∅ id ↔ Closed R := by
  refine ⟨necessary _, ?_⟩
  intro c xs a
  constructor
  · intro h
    apply consequence_iff.mpr
    intro w hw
    exact c.compose w.seed xs a (fun x hx =>
      hw.models_set (φ := x) (.inr ⟨x, hx, rfl⟩)) h
  intro h
  apply consequence_iff.mp h (𝓜 := ⟨xs⟩)
  constructor
  rintro p (empty | ⟨x, hx, rfl⟩)
  · exact (Set.notMem_empty _ empty).elim
  exact c.premise xs x hx

/-- The canonical context has a model, including when it entails every sentence.
This is a statement about closure, independent of any substantive interpretation. -/
theorem canonical_support (c : Closed R) (xs : List A) (a : A) :
    Context.Support (World R) (translate ∅ id xs) a ↔ R xs a := by
  have h := canonical_iff.mpr c xs a
  refine ⟨fun k => h.mpr k.follows, fun k => ⟨⟨⟨xs⟩, ⟨?_⟩⟩, h.mp k⟩⟩
  rintro p (empty | ⟨x, hx, rfl⟩)
  · exact (Set.notMem_empty _ empty).elim
  exact c.premise xs x hx

open Philosophy.Arguments.Incompatibility.Reconstruction
open Philosophy.Logic.Reasons
open Philosophy.Connections.Reasons

variable {α : Type}

/-- The single-conclusion part of an arbitrary base after the NMMS extension. -/
def fragment [DecidableEq α] (I : Base α) : Inference α :=
  fun xs a => Derives I (liftBase (display xs [a]))

private theorem replace_list {B : Rule α} (X : Ctx α) (a : α) (ys : List α)
    (supply : ∀ y ∈ ys, Entails B X [y])
    (step : Entails B (plus X (listed ys)) [a]) : Entails B X [a] := by
  induction ys with
  | nil =>
    have e : plus X (listed []) = X := ctx_eq fun _ => by simp [plus, listed]
    rwa [e] at step
  | cons y ys ih =>
    apply ih (fun z hz => supply z (List.mem_cons_of_mem _ hz))
    have expand : plus (plus X (listed ys)) (one y) = plus X (listed (y :: ys)) :=
      ctx_eq fun _ => by simp [plus, listed, one, or_left_comm, or_comm]
    have join : plus X (plus X (listed ys)) = plus X (listed ys) :=
      ctx_eq fun _ => by simp [plus]
    rw [← join]
    apply cut (supply y (List.mem_cons_self ..))
    intro z hz
    rw [List.mem_singleton.mp hz, expand]
    exact step

/-- Persistence is used to admit a premise and to add context. The elimination
of intermediate claims uses the earlier incompatibility calculus's own cut. -/
theorem persistent_closed [DecidableEq α] {B : Rule α} (up : Persists B) :
    Closed (fragment (fromConflicts B)) := by
  constructor
  · intro xs a ha
    apply (finite_transfer B xs [a]).mpr
    intro Z test
    apply up _ (test a (List.mem_singleton_self _))
    rintro x (hx | rfl)
    · exact .inl hx
    exact .inr ha
  intro xs ys b each step
  apply (finite_transfer B xs [b]).mpr
  apply replace_list (listed xs) b ys (fun a ha => (finite_transfer B xs [a]).mp (each a ha))
  exact fun Z test => up (fun _ h => h.imp id Or.inr) ((finite_transfer B ys [b]).mp step Z test)

theorem persistent_representation [DecidableEq α] {B : Rule α} (up : Persists B) :
    let R := fragment (fromConflicts B)
    Represents (World R) R ∅ id :=
  canonical_iff.mpr (persistent_closed up)

open Toy.Atom

theorem defeat :
    fragment Toy.base [p] q ∧ ¬ fragment Toy.base [p, r] q := by
  unfold fragment
  simp only [conservative]
  constructor
  · simpa [display] using Toy.contrasts.1
  · simpa [display] using Toy.contrasts.2.1

/-- The same obstruction applies even with an arbitrary fixed background
and with completely different target formulas and models. -/
theorem no_fixed_representation (background : Set F) (f : Toy.Atom → F) :
    ¬Represents M (fragment Toy.base) background f := by
  intro h
  apply defeat.2
  apply (necessary M h).weaken _ defeat.1
  simp

/-- On adding a premise to a consistent context we might lose model
existence. Failure of weakening alone would therefore say too little
about an encoding by Support. Use a different triple from the same base. -/
theorem failed_discharge :
    fragment Toy.base [p] q ∧ fragment Toy.base [q, p] v ∧ ¬ fragment Toy.base [p] v := by
  obtain ⟨pq, _, _, _, pqv, pv, _⟩ := Toy.contrasts
  unfold fragment
  simp only [conservative]
  refine ⟨?_, ?_, ?_⟩
  · simpa [display] using pq
  · rw [Finset.insert_comm] at pqv
    simpa [display] using pqv
  · simpa [display] using pv

theorem no_fixed_support (background : Set F) (f : Toy.Atom → F) :
    ¬∀ xs a, fragment Toy.base xs a ↔ Context.Support M (translate background f xs) (f a) := by
  intro h
  obtain ⟨pq, pqv, pv⟩ := failed_discharge
  have first := (h [p] q).mp pq
  have second := (h [q, p] v).mp pqv
  apply pv
  apply (h [p] v).mpr
  apply Context.support_of_discharge first.possible first.follows
  have same : insert (f q) (translate background f [p]).premises =
      (translate background f [q,p]).premises := by
    ext z
    simp [translate, Context.premises, eq_comm, or_left_comm, or_comm, or_assoc]
  rw [same]
  exact second.follows

end Philosophy.Connections.FixedModels
end
