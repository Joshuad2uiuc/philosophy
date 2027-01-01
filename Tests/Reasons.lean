module

import Philosophy.Logic.Reasons.Controls

namespace ReasonsTests
open Philosophy.Logic.Reasons Signed Formula

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/- The right conditional rule also inverts if the same formula occurs in
the surrounding context. The remaining occurrence must stay there. -/
example (I : Base α) (a b : Formula α) :
    Derives I {right (imp a b)} ↔
      Derives I {left a, right b, right (imp a b)} := by
  simpa using (imp_right_iff (I := I) (a := a) (b := b) (s := {right (imp a b)}))

/- Distinct syntax with identical interpretations still counts once. Test
a branching role with its double negation and arbitrary side formulas. -/
example (v : α → Content β) (a b : Formula α) (s : Sequent (Formula α)) :
    expand v (insert (left (disj a b)) (insert (left (neg (neg (disj a b)))) s)) =
      expand v (insert (left (disj a b)) s) := by
  simp only [expand_insert, side, interpret, ← Family.join_assoc, Family.join_idem]

/- The two implications of the right negation rule include the case of
an empty succedent. -/
example (I : Base α) (a : Formula α) :
    Derives I {right (neg a)} ↔ Derives I {left a} :=
  neg_right_iff (s := ∅)

open Toy.Atom

/- The incompatibility of s and t is defeated by adding u. -/
example :
    Derives Toy.base {right (neg (conj (atom s) (atom t)))} ∧
    ¬ Derives Toy.base {right (neg (conj (atom s) (atom t))), left (atom u)} := by
  refine ⟨Toy.explicit.2.1, fun h => Toy.contrasts.2.2.2.1 ?_⟩
  apply (conservative ..).mp
  simpa [liftBase, literal] using conj_left_iff.mp (neg_right_iff.mp h)

/- One fit model validates p ⇒ v, while a second fit model refutes it. -/
example :
    (∃ J : Base Toy.Atom, Fit Toy.base J canonical ∧
      Holds J canonical (liftBase {left p, right v})) ∧
    ¬Derives Toy.base (liftBase {left p, right v}) := by
  let J : Base Toy.Atom := fun c => Toy.base c ∨ c = {left p, right v}
  have fit : Fit Toy.base J canonical := fun c h => (canonical_holds J c).mpr (.inl h)
  refine ⟨⟨J, fit, (canonical_holds J _).mpr (.inr rfl)⟩, ?_⟩
  intro h
  have h' := (fit_iff _ _).mp h Toy.Atom Toy.base canonical (canonical_fit _)
  exact Toy.contrasts.2.2.2.2.2.1 ((canonical_holds _ _).mp h')

/- The one-letter test cannot be repaired merely by changing the
representative of the same role. -/
example : ¬∃ X : Family Bool, Robust Raw.frame X.members = Robust Raw.frame Raw.premise :=
  fun h => not_idempotent (closed_representative_iff.mpr h)

/- Why exclude the empty candidate in weakening_of_mixed_cut? The empty
sequent cannot be a premise of Mixed-Cut. -/
example : ∃ I : Base Unit, Containment I ∧ MixedCut I ∧ ¬Weakening I := by
  let I : Base Unit := fun s => s = ∅ ∨ Overlap s
  refine ⟨I, fun _ h => .inr h, ?_, ?_⟩
  · intro s t a h k
    cases a
    simp [I, overlap_iff] at h k
    obtain ⟨_, hs⟩ := h
    obtain ⟨_, ht⟩ := k
    exact .inr ((overlap_iff _).mpr ⟨(), Finset.mem_union_left t hs, Finset.mem_union_right s ht⟩)
  · intro weak
    have h := weak ∅ {left ()} (.inl rfl)
    simp [I, Overlap, swapSide] at h

end ReasonsTests
