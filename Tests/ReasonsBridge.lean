module

import Philosophy.Connections.Reasons

namespace ReasonsBridgeTests
open Philosophy.Connections.Reasons
open Philosophy.Arguments.Incompatibility.Reconstruction
open Philosophy.Logic.Reasons
open Signed Formula Claim

/- The original Claim type has no fixed equality procedure. Here the
finite sets use classical equality locally. -/
open scoped Classical

/- The stronger fruit inference and the pair-only failure are expressed
by exactly the same conditional across the two translated bases. -/
example :
    let c := right (imp (conj (atom berry) (atom red)) (atom unripe))
    Derives (fromConflicts clashes) {c} ∧ ¬Derives (fromConflicts (binary clashes)) {c} := by
  have e : listed [berry, red] = pair berry red :=
    ctx_eq fun _ => by simp [listed, pair, plus, one]
  have transfer (B : Rule Claim) := explicit_transfer B berry unripe [red] []
  simp only [e, collect] at transfer
  exact ⟨(transfer _).mpr fruit_inference.2.1,
    fun h => fruit_inference.2.2 ((transfer _).mp h)⟩

/- Replacing conflicts by pairs can also introduce a conclusion from
nothing. This is the opposite error from the previous test. -/
example :
    Derives (fromConflicts (binary clashes)) {right (atom berry)} ∧
    ¬Derives (fromConflicts clashes) {right (atom berry)} := by
  have e : listed ([] : List Claim) = nilC := ctx_eq fun _ => by simp [listed, nilC]
  have transfer (B : Rule Claim) := finite_transfer B [] [berry]
  simp [e, display, liftBase, literal] at transfer
  exact ⟨(transfer _).mpr false_positive.1, fun h => false_positive.2 ((transfer _).mp h)⟩

/- The entire triple conflicts. Its constituent pairs alone do not
suffice to license the negation. -/
example :
    let c := right (neg (conj (atom berry) (conj (atom red) (atom ripe))))
    Derives (fromConflicts clashes) {c} ∧ ¬Derives (fromConflicts (binary clashes)) {c} := by
  have e : listed [berry, red, ripe] = tray :=
    ctx_eq fun _ => by simp [listed, tray, plus, pair, one]
  have transfer {B : Rule Claim} (up : Persists B) := clash_transfer up berry [red, ripe]
  simp only [e, collect] at transfer
  exact ⟨(transfer keeps_clashes).mpr triple.1, fun h =>
    triple.2 ((transfer (binary_persists _)).mp h)⟩

/- Check that the hypothesis about extensions actually reaches a complex
premise without turning the original implication around. -/
example :
    Derives (fromConflicts clashes)
      {right (imp (atom cat) (atom mammal)), left (disj (atom red) (atom ripe))} ∧
    ¬Derives (fromConflicts clashes) {right (imp (atom mammal) (atom cat))} := by
  have transfer (a b : Claim) := explicit_transfer clashes a b [] []
  have eq (a : Claim) : listed [a] = one a := ctx_eq fun _ => List.mem_singleton
  simp only [collect, eq] at transfer
  refine ⟨?_, fun h => cat_test.2.1 ((transfer _ _).mp h)⟩
  simpa using extended_weakening keeps_clashes _ {left (disj (atom red) (atom ripe))}
    ((transfer _ _).mpr cat_test.1)

/- With multiple conclusions it is enough to pass one disjunct. The
converse conditional with the single conclusion cat still fails. -/
example : Derives (fromConflicts clashes)
    {right (imp (atom cat) (disj (atom mammal) (atom dog)))} := by
  apply (explicit_transfer clashes cat mammal [] [dog]).mpr
  have eq : listed [cat] = one cat := ctx_eq fun _ => List.mem_singleton
  rw [eq]
  intro Z test
  exact cat_test.1 Z fun a ha => test a (by simp [List.mem_singleton.mp ha])

/- Nothing in the choice of new conflict rule can bypass this obstruction. -/
example (B : Rule Toy.Atom) :
    ¬∀ xs a, Toy.base (display xs [a]) ↔
      Derives (fromConflicts B) (liftBase (display xs [a])) := by
  intro agree
  apply cut_obstruction B id
  intro xs a
  simpa using (agree xs a).trans (finite_transfer B xs [a])

end ReasonsBridgeTests
