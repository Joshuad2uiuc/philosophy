module

public import Philosophy.Arguments.Incompatibility.Reconstruction
public import Philosophy.Logic.Reasons.Controls

/-!
# From incompatibility tests to finite NMMS

This is a comparison of two reconstructions. We use the Brandom–Aker
incompatibility test in `Incompatibility.Reconstruction` to supply exactly
the atomic axioms for Hlobil's finite NMMS (ch. 3 in Hlobil and Brandom,
*Reasons for Logic, Logic for Reasons*, pp. 109–115). This choice of base
is ours. Every test context Z from the earlier semantics remains available,
including infinite ones. Only the displayed premises and conclusions must
be finite. The right side has its original disjunctive reading.

The transfer includes a single theorem expressing a many-to-many inference.
It does not identify arbitrary NMMS reason relations with incompatibility
tests. The base T from pp. 118–119 distinguishes them in two ways.
-/

@[expose] public section
namespace Philosophy.Connections.Reasons

open Philosophy.Arguments.Incompatibility.Reconstruction
open Philosophy.Logic.Reasons
open Signed Formula

variable {A : Type} {B : Rule A}

/-- A base obtained by testing every context that rules out each conclusion. -/
def fromConflicts (B : Rule A) : Base A := fun s =>
  ∀ Z, (∀ p, right p ∈ s → B (plus Z (one p))) → B (plus Z (fun a => left a ∈ s))

theorem base_weakening [DecidableEq A] (up : Persists B) : Weakening (fromConflicts B) := by
  intro s t h Z test
  apply up _ (h Z fun p hp => test p (Finset.mem_union_left _ hp))
  exact fun _ hp => hp.imp id (Finset.mem_union_left _)

/-- Containment needs persistence in this proof because other premises
may accompany the repeated claim. -/
theorem base_containment (up : Persists B) : Containment (fromConflicts B) := by
  intro s both Z test
  obtain ⟨a, ha, h⟩ := (overlap_iff _).mp both
  apply up _ (test a h)
  rintro p (hp | rfl)
  · exact .inl hp
  · exact .inr ha

variable [DecidableEq A]

/-- Forget only order and repeated occurrences on a given side. -/
def display (xs ys : List A) : Sequent A :=
  (xs.map left ++ ys.map right).toFinset

theorem display_iff (B : Rule A) (xs ys : List A) :
    fromConflicts B (display xs ys) ↔ Entails B (listed xs) ys := by
  have eq : (fun a => left a ∈ display xs ys) = listed xs :=
    ctx_eq fun _ => by simp [display, listed]
  unfold fromConflicts
  rw [eq]
  simp [Entails, display]

/-- Both directions hold without assuming persistence or finitarity. -/
theorem finite_transfer (B : Rule A) (xs ys : List A) :
    Derives (fromConflicts B) (liftBase (display xs ys)) ↔ Entails B (listed xs) ys :=
  (conservative ..).trans (display_iff ..)

/-- In the union-closed representative semantics, all interpretations fit
for the translated base agree on the old positive consequences. For every
failure there is a countermodel among those interpretations. -/
theorem fit_transfer (B : Rule A) (xs ys : List A) :
    Entails B (listed xs) ys ↔
      ∀ (C : Type) [DecidableEq C] (J : Base C) (v : A → Content C),
        Fit (fromConflicts B) J v → Holds J v (liftBase (display xs ys)) :=
  (finite_transfer ..).symm.trans (fit_iff ..)

theorem empty_transfer (up : Persists B) (xs : List A) :
    Derives (fromConflicts B) (liftBase (display xs [])) ↔ B (listed xs) :=
  (finite_transfer ..).trans (empty_out up _)

/-- The head ensures that no nullary connective is needed. -/
def collect (op : Formula A → Formula A → Formula A) (a : A) : List A → Formula A
  | [] => atom a
  | x :: xs => op (atom a) (collect op x xs)

theorem collect_left (I : Base A) (a : A) (xs : List A) (s : Sequent (Formula A)) :
    Derives I (insert (left (collect conj a xs)) s) ↔
      Derives I (((a :: xs).map (fun x => left (atom x))).toFinset ∪ s) := by
  induction xs generalizing a s with
  | nil => simp [collect]
  | cons x xs ih =>
    rw [collect, conj_left_iff, Finset.insert_comm, ih]
    simp

theorem collect_right (I : Base A) (b : A) (ys : List A) (s : Sequent (Formula A)) :
    Derives I (insert (right (collect disj b ys)) s) ↔
      Derives I (((b :: ys).map (fun y => right (atom y))).toFinset ∪ s) := by
  induction ys generalizing b s with
  | nil => simp [collect]
  | cons y ys ih =>
    rw [collect, disj_right_iff, Finset.insert_comm, ih]
    simp

/-- A single conditional makes the old test explicit. Its antecedent
collects all premises and its consequent disjoins all conclusions. -/
theorem explicit_transfer (B : Rule A) (a b : A) (xs ys : List A) :
    Derives (fromConflicts B) {right (imp (collect conj a xs) (collect disj b ys))} ↔
      Entails B (listed (a :: xs)) (b :: ys) := by
  refine (imp_right_iff (s := ∅)).trans ?_
  rw [collect_left, ← finite_transfer]
  rw [Finset.union_comm, Finset.insert_union, collect_right, Finset.empty_union,
    Finset.union_comm]
  simp [liftBase, display, List.toFinset_map, Finset.image_union,
    Finset.image_image, Function.comp_def, literal, Finset.insert_comm]


/-- The negation rule tests an actual clash under persistence. -/
theorem clash_transfer (up : Persists B) (a : A) (xs : List A) :
    Derives (fromConflicts B) {right (neg (collect conj a xs))} ↔
      B (listed (a :: xs)) := by
  refine (neg_right_iff (s := ∅)).trans ?_
  rw [collect_left, ← empty_transfer up]
  simp [liftBase, display, List.toFinset_map, Finset.image_image, Function.comp_def, literal]

/-- NMMS has Weakening exactly when its atomic relation has it.
The forward direction uses conservativity. In the reverse direction each
new candidate is a union with an old candidate. -/
theorem weakening_iff (I : Base A) : Weakening (Derives I) ↔ Weakening I := by
  constructor
  · intro weak s t h
    apply (conservative _ _).mp
    unfold liftBase
    rw [Finset.image_union]
    exact weak _ _ (.base h)
  · intro weak s t h
    induction t using Finset.induction_on with
    | empty => simpa using h
    | insert a t _ ih =>
      rw [Finset.union_insert, derives_iff, expand_insert]
      rintro _ ⟨x, _, y, hy, rfl⟩
      rw [Finset.union_comm]
      exact weak _ _ (derives_iff.mp ih y hy)

theorem extended_weakening (up : Persists B) : Weakening (Derives (fromConflicts B)) :=
  (weakening_iff _).mpr (base_weakening up)

open Toy.Atom

/-- Even a map that sends every signed formula to an arbitrary signed
formula cannot preserve and reflect all derivability this way. Its action
on contexts must be pointwise. A context-sensitive translation stays open. -/
theorem nonpersistent_obstruction (up : Persists B) :
    ¬∃ f : Signed (Formula Toy.Atom) → Signed (Formula A),
      ∀ s, Derives Toy.base s ↔ Derives (fromConflicts B) (s.image f) := by
  rintro ⟨f, agree⟩
  apply Toy.nonpersistent.2
  apply (agree _).mpr
  have h := (agree _).mp Toy.nonpersistent.1
  simpa using extended_weakening up _ {f (left (atom r))} h

omit [DecidableEq A] in
/-- Dropping persistence does not restore the three single-conclusion
judgments from the first CT failure. The old cut theorem still applies.
No injectivity or surjectivity of the letter map is needed. -/
theorem cut_obstruction (B : Rule A) (f : Toy.Atom → A) :
    ¬∀ xs a, Toy.base (display xs [a]) ↔
      Entails B (listed (xs.map f)) [f a] := by
  intro agree
  obtain ⟨pq, _, _, _, pqv, pv, _⟩ := Toy.contrasts
  have first := (agree [p] q).mp (by simpa [display] using pq)
  have second := (agree [p, q] v).mp (by simpa [display] using pqv)
  have e : plus (listed ([p].map f)) (one (f q)) = listed ([p, q].map f) :=
    ctx_eq fun _ => by simp [plus, listed, one]
  have last : Entails B (plus (listed ([p].map f)) (listed ([p].map f))) [f v] := by
    apply cut first
    intro y hy
    rw [List.mem_singleton.mp hy, e]
    exact second
  rw [with_self] at last
  apply pv
  simpa [display] using (agree [p] v).mpr last

end Philosophy.Connections.Reasons
end
