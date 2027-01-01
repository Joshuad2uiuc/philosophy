[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Modal.lean) · [Client tests](../../Tests/StudyModal.lean) · [Assumptions](../../Catalog/logics/studies/readings/phil-multimodallogic.json)

# Multi-modal logic and product frames

**Does reversing the order of two kinds of move also let us reconcile two different first moves?**

Two accessibility relations give distinct boxes and diamonds. On a product, each relation changes only its own coordinate. We compare these products with arbitrary pairs of relations on one set of worlds.

## Can a horizontal move followed by a vertical move be reversed in order on a product?

Yes. Choose the same final coordinates in the other order. The same construction joins any two first moves along different coordinates, so the Church–Rosser law holds as well.

[`product_laws`](../../Philosophy/Logic/Studies/Modal.lean#L233) · [Record](../../Catalog/logics/studies/results/phil-multimodallogic-product-laws.json)

## What does ◇₁□₂p → □₂◇₁p require of two arbitrary relations?

Every pair of outgoing moves, one of each kind, must lead to points that can reach a common endpoint by taking the other kind of move. To detect a missing endpoint, let p hold exactly at the second-relation successors of the first destination.

[`church_rosser_iff`](../../Philosophy/Logic/Studies/Modal.lean#L217) · [Record](../../Catalog/logics/studies/results/phil-multimodallogic-church-rosser-iff.json)

## If the diamonds commute, must the Church–Rosser law hold?

No. A hub leads to two separate destinations where the only move is to stay. Give the second relation an extra option to wait at the hub. Either order yields the same possible endpoints, but choosing different exits first prevents a meeting.

[`commute_without_convergence`](../../Philosophy/Logic/Studies/Modal.lean#L265) · [Record](../../Catalog/logics/studies/results/phil-multimodallogic-commute-without-convergence.json)

## Scope

The results concern two interaction laws. They do not characterize every product frame or establish completeness for product logics.

## Sources and credit

- [SEP · Philosophical Aspects of Multi-Modal Logic](https://plato.stanford.edu/entries/phil-multimodallogic/#Prod), §3.2, Product. Sonja Smets and Fernando Velázquez-Quesada describe coordinatewise accessibility, commuting modalities and the Church–Rosser interaction law.

## Compare

[Neighborhood semantics for evidence](neighborhood.md) · [Impossible worlds and limits on inference](impossible-worlds.md)
