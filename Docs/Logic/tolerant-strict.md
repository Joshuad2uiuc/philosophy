[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Tolerance.lean) · [Client tests](../../Tests/StudyTolerance.lean) · [Assumptions](../../Catalog/logics/studies/readings/tolerant-strict.json)

# Tolerant–strict consequence (TS)

**What survives when a premise can be undecided but a conclusion must be true?**

TS accepts true or middle premises and requires a strictly true conclusion. The strong Kleene tables stay fixed. Identity for a formula means that the formula alone entails itself.

## Without constants or restrictions on the atoms, can any formula entail itself?

No. Assign every atom the middle value. Every formula stays in the middle, so every premise is acceptable and every conclusion fails. The same valuation defeats every TS inference in this fragment.

[`baseTS`](../../Philosophy/Logic/Studies/Tolerance.lean#L259) · [`identity_iff`](../../Philosophy/Logic/Studies/Tolerance.lean#L179) · [Record](../../Catalog/logics/studies/results/tolerant-strict-basets.json)

## Can fixing truth constants alone make a TS conclusion genuinely depend on its premises?

No. Set the remaining atoms to the middle. This gives a least informative valuation. If the premises can all be accepted and the inference is valid, the conclusion must already hold without any premises.

[`constantsTS`](../../Philosophy/Logic/Studies/Tolerance.lean#L228) · [`leastTS`](../../Philosophy/Logic/Studies/Tolerance.lean#L199) · [Record](../../Catalog/logics/studies/results/tolerant-strict-constantsts.json)

## A report says both that a signal is on and that a second test passed. What if only the signal must be bivalent?

Accepting the report now forces the signal to be true. The other test can stay undecided, so the report still fails to entail itself. We can use Cut to conclude that the signal is on or the test passed. TS always permits Cut because strict truth suffices for a tolerant premise.

[`Switch.projection_cut`](../../Philosophy/Logic/Studies/Tolerance.lean#L340) · [`Switch.reliable_projection`](../../Philosophy/Logic/Studies/Tolerance.lean#L323) · [`ts_cut`](../../Philosophy/Logic/Studies/Tolerance.lean#L171) · [Record](../../Catalog/logics/studies/results/tolerant-strict-switch-projection-cut.json)

## Scope

The first case allows every three-valued assignment. Later cases explicitly vary which valuations are allowed. Requiring a particular signal to be bivalent is our restriction on the example.

## Sources and credit

- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#InfeManyValu), §5.2, Inferential many-valuedness, schema 1. João Marcos, Adam Přenosil and Paul Egré trace this consequence pattern to Malinowski and distinguish the form of identity that fails from other forms of reflexivity.
- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#TwoThreTrutValuGapsGlut), §2.2, From two to three truth values. The strong Kleene operations preserve the middle when every input is middle. The comparison with LP changes the interpretation of that value.
- [Inferences and Metainferences in ST](https://doi.org/10.1007/s10992-020-09560-x), §1, pp. 1058–1061, especially p. 1059 and note 4. The authors give the four combinations of standards and explain why the absence of valid TS inferences depends on the language.

## Compare

[Strict–tolerant consequence (ST)](strict-tolerant.md) · [Strong Kleene logic and its neighbors](logic-manyvalued.md)
