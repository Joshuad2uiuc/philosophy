[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Indeterminacy.lean) · [Client tests](../../Tests/StudyIndeterminacy.lean) · [Assumptions](../../Catalog/logics/studies/readings/vagueness.json)

# Supervaluation and vagueness

**Can two borderline claims have a definite logical connection?**

Each admissible cutoff makes every size at or above it large. A claim is supertrue when it holds at every cutoff. Strong Kleene logic (K3) starts with the same atomic verdicts and combines them using three-valued truth tables.

## If a size is borderline, does it have to be either large or not large?

The disjunction is supertrue. Every cutoff resolves it, although neither side holds at all cutoffs. In K3 both sides and their disjunction receive a gap.

[`Vague.borderline_excluded_middle`](../../Philosophy/Logic/Studies/Indeterminacy.lean#L114) · [Record](../../Catalog/logics/studies/results/vagueness-vague-borderline-excluded-middle.json)

## With cutoffs 2, 3 and 4, does largeness at size 2 imply largeness at 3? Can we reverse the implication?

Every cutoff validates the forward implication. Cutoff 3 defeats the reverse. K3 gives both material implications a gap because both sizes are borderline.

[`Vague.direction_matters`](../../Philosophy/Logic/Studies/Indeterminacy.lean#L141) · [Record](../../Catalog/logics/studies/results/vagueness-vague-direction-matters.json)

## If every cutoff is positive, must all precisifications agree on where largeness begins?

No. Each positive cutoff c puts the switch between c − 1 and c. Two different admissible cutoffs therefore rule out any shared pair.

[`Vague.boundary_without_uniform_witness`](../../Philosophy/Logic/Studies/Indeterminacy.lean#L155) · [Record](../../Catalog/logics/studies/results/vagueness-vague-boundary-without-uniform-witness.json)

## Scope

The examples assume one monotone scale and a specified interval of integer cutoffs. The question of which precisifications are admissible in ordinary speech remains open. The boundary example quantifies over sizes in Lean.

## Sources and credit

- [SEP · Vagueness](https://plato.stanford.edu/entries/vagueness/#Sup), §5, Supervaluationism. Roy Sorensen explains how sharpening a vague predicate preserves excluded middle and why a boundary can exist without a definite location.
- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#TwoThreTrutValuGapsGlut), §2.2, From two to three truth values: gaps and gluts. João Marcos, Adam Přenosil and Paul Egré give Kleene’s three-valued operations. Here negation fixes the gap and disjunction takes the maximum in the order false, gap, true.
- [Vagueness, Truth and Logic](https://semantics.uchicago.edu/kennedy/classes/s06/readings/fine75.pdf), pp. 269–273, three-valued connectives and complete admissible specifications. Fine’s discussion motivates testing whether shared constraints on admissible interpretations can distinguish compounds whose parts receive the same three-valued verdicts.

## Compare

[Łukasiewicz, Gödel and product fuzzy logics](logic-fuzzy.md)
