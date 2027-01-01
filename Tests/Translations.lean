module

import Philosophy.Connections.Designated
import Philosophy.Connections.FixedModels

namespace TranslationTests

open Philosophy.Foundation
open Philosophy.Connections.Designated
open Philosophy.Logic.Bilateral
open Counterexample

def dispute : Context (Formula Bool) := ⟨{p}, {p.neg}⟩

/- Use an intermediate claim that is not one of the two premises. -/
theorem from_dispute :
    Context.Support (Point LP Bool) dispute ((p.conj p.neg).disj q) := by
  apply discharge (a := p.conj p.neg)
  · exact explosion.satisfiable
  · exact (of_premise (.inl rfl)).adjoin (of_premise (.inr rfl))
  · intro w m
    exact (holds_disj ..).mpr (.inl (m.holds _ (Set.mem_insert _ _)))

example : Context.Support (Point FDE Bool) (complete dispute) ((p.conj p.neg).disj q) :=
  (transfer ..).mp from_dispute

example : ¬ Context.Support (Point LP Bool) dispute q :=
  fun h => not_lp_explosion (consequence_iff.mp h.follows)

/- Ordinary classical consequence holds vacuously. Support still fails. -/
example : FFL.Semantics.Consequence (Point Bivalent Bool) dispute.premises q ∧
    ¬ Context.Support (Point Bivalent Bool) dispute q :=
  ⟨consequence_iff.mpr (classical_explosion p q),
   fun h => classical_contradiction_unsatisfiable p (possible_iff.mp h.possible)⟩

example (Γ : Set (Formula Bool)) :
    Context.Support (Point FDE Bool) ((complete dispute).withLocals Γ) (q.disj q.neg) := by
  apply (transfer_after_replacement ..).mp
  exact support_iff.mpr ⟨lp_satisfiable _, fun w m =>
    valid_iff.mp (lp_excluded_middle q) w m.admissible⟩

open Philosophy.Connections.FixedModels
open Philosophy.Connections.Reasons
open Philosophy.Logic.Reasons.Toy (base)
open Philosophy.Arguments.Incompatibility.Reconstruction

open scoped Classical

/- A previously proved material inference now has a Foundation witness. -/
example :
    Context.Support (World (fragment (fromConflicts clashes)))
      (translate ∅ id [Claim.berry, Claim.red]) Claim.unripe := by
  apply (canonical_support (persistent_closed keeps_clashes) _ _).mpr
  apply (finite_transfer ..).mpr
  have eq : listed [Claim.berry, Claim.red] =
      Philosophy.Arguments.Incompatibility.Reconstruction.pair Claim.berry Claim.red :=
    ctx_eq fun _ => by simp [listed, Philosophy.Arguments.Incompatibility.Reconstruction.pair,
      one, plus]
  rw [eq]
  exact fruit_inference.2.1

/- Even giving every letter a complex LP translation and adding arbitrary
fixed axioms cannot recover the defeasible toy relation. -/
example (f : Philosophy.Logic.Reasons.Toy.Atom → Formula Bool) (Δ : Set (Formula Bool)) :
    ¬ Represents (Point LP Bool) (fragment base) Δ f :=
  no_fixed_representation _ _ _

example (f : Philosophy.Logic.Reasons.Toy.Atom → Formula Bool) (Δ : Set (Formula Bool)) :
    ¬∀ xs a, fragment base xs a ↔ Context.Support (Point FDE Bool) (translate Δ f xs) (f a) :=
  no_fixed_support _ _ _

end TranslationTests
