[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Quantum.lean) · [Client tests](../../Tests/StudyQuantum.lean) · [Assumptions](../../Catalog/logics/studies/readings/qt-quantlog.json)

# Quantum logic with two polarization tests

**When can a pair of measurement outcomes support ordinary Boolean reasoning?**

Six events form a finite orthomodular lattice. Four rays represent two orthogonal pairs in a plane. Meet represents intersection, join represents span and consequence follows inclusion. Each test supplies a Boolean block.

## Does splitting a horizontal ray along two diagonal alternatives recover the ray?

No. The diagonals span the plane, but each intersection with horizontal is zero. Splitting along horizontal and vertical instead recovers the horizontal ray.

[`horizontal_split`](../../Philosophy/Logic/Studies/Quantum.lean#L113) · [Record](../../Catalog/logics/studies/results/qt-quantlog-horizontal-split.json)

## Does reversing two confirmed filters change the final ray?

Yes. With horizontal and rising diagonal, Sasaki projection gives the last confirmed ray in each order, despite zero intersection. Confirming vertical after horizontal gives zero.

[`filter_order`](../../Philosophy/Logic/Studies/Quantum.lean#L135) · [Record](../../Catalog/logics/studies/results/qt-quantlog-filter-order.json)

## Can a card listing one outcome for each test evaluate every meet as Boolean conjunction?

The card works within each test. Its two chosen rays are both marked true yet intersect at zero, defeating any extension of the Boolean meet rule to every pair.

[`outcome_choices`](../../Philosophy/Logic/Studies/Quantum.lean#L178) · [Record](../../Catalog/logics/studies/results/qt-quantlog-outcome-choices.json)

## Scope

The model takes incidence rules as given. It does not derive the geometry from Hilbert space, assign Born probabilities or rule out one definite outcome per test.

## Sources and credit

- [SEP · Quantum Logic and Probability Theory](https://plato.stanford.edu/entries/qt-quantlog/#LogiProj), §1.2, The “Logic” of Projections, Lemma 1.1. Alexander Wilce relates projection order to subspace inclusion and commuting projections to a common Boolean algebra.
- [SEP · Quantum Logic and Probability Theory](https://plato.stanford.edu/entries/qt-quantlog/#TestSpac), §3.2, Test Spaces. Wilce’s account of states on tests motivates selecting one outcome in each of two disjoint tests.
- [SEP · Quantum Logic and Probability Theory](https://plato.stanford.edu/entries/qt-quantlog/#CondCoveLaw), §5.1, Conditioning and the Covering Law. Wilce gives the Sasaki projection as a candidate for the state after confirmation.
- [The Logic of Quantum Mechanics](https://doi.org/10.2307/1968621), §10, The distributive identity. Their counterexample uses a proposition and its complement to show failure of distributivity. We adapt the pattern to four rays.

## Compare

[Algebraic propositional logic](logic-algebraic-propositional.md)
