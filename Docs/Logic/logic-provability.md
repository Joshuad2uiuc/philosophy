[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Provability.lean) · [Client tests](../../Tests/StudyProvability.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-provability.json)

# Provability logic GL

**On which frames is Löb's principle □(□p → p) → □p valid?**

We read the provability box as truth at every successor. Löb's principle holds for every valuation exactly when accessibility is transitive and its converse is well-founded, so a proof about a world may use the result at each successor.

## Does reversing the strict order on the natural numbers change the validity of Löb's principle?

Yes. Moving to smaller numbers permits induction on starting height. Moving to larger numbers is still transitive but always allows another step. For p false everywhere, □p fails everywhere, making □(□p → p) true.

[`two_orders`](../../Philosophy/Logic/Studies/Provability.lean#L57) · [Record](../../Catalog/logics/studies/results/logic-provability-two-orders.json)

## Is decreasing height enough if a three-point chain loses its shortcut?

No. Keeping only 2 → 1 and 1 → 0 preserves decreasing height. Löb's principle implies transitivity, which would require the missing edge 2 → 0.

[`missing_shortcut`](../../Philosophy/Logic/Studies/Provability.lean#L69) · [Record](../../Catalog/logics/studies/results/logic-provability-missing-shortcut.json)

## On a frame validating Löb's principle, which proposition satisfies p ↔ ¬□p everywhere?

The proposition ¬□⊥ works. Applying Löb's principle to falsity shows that any solution must agree with it at every world.

[`fixed_point`](../../Philosophy/Logic/Studies/Provability.lean#L88) · [Record](../../Catalog/logics/studies/results/logic-provability-fixed-point.json)

## Scope

This is a modal frame characterization and one fixed point calculation. It leaves the general fixed point theorem, deductive completeness and the arithmetical interpretation of provability open.

## Sources and credit

- [SEP · Provability Logic](https://plato.stanford.edu/entries/logic-provability/#AxioRule), §2.1, Axioms and rules. Rineke (L.C.) Verbrugge gives the axiom of GL corresponding to Martin Löb's theorem.
- [SEP · Provability Logic](https://plato.stanford.edu/entries/logic-provability/#CharModaSoun), §3.1, Characterization and modal soundness. Verbrugge states the characterization using transitivity and converse well-foundedness. We express the latter with Lean's induction principle.
- [SEP · Provability Logic](https://plato.stanford.edu/entries/logic-provability/#FixePoinTheo), §2.2, The fixed point theorem. Verbrugge's example of a sentence asserting its own unprovability supplies the particular fixed point equation.

## Compare

[Normal modal logic from K to S5](logic-modal.md)
