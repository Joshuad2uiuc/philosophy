[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/KleeneOrder.lean) · [Client tests](../../Tests/StudyKleeneOrder.lean) · [Assumptions](../../Catalog/logics/studies/readings/kleene-order.json)

# Kleene’s logic of order (KO)

**Which inferences preserve every lower bound on the truth of the premises?**

False, intermediate and true have degrees 0, ½ and 1. Conjunction takes the minimum, disjunction the maximum and negation subtracts the degree from 1. Preserving both nonzero thresholds gives exactly the inferences shared by K₃ and Priest’s LP.

## Does “smoke and no smoke” entail “alarm or no alarm”?

Yes in KO. The premise reaches at most ½ and the conclusion at least ½. The premise alone cannot force an alarm, and the disjunction can fall below 1 without premises. In FDE the inference fails when smoke has both signs and the alarm has neither.

[`Examples.split`](../../Philosophy/Logic/Studies/KleeneOrder.lean#L156) · [Record](../../Catalog/logics/studies/results/kleene-order-examples-split.json)

## Suppose either the smoke reports contradict each other or there is a drill. Can we still conclude “alarm or no alarm”?

Only if the alternative itself supports that conclusion. A definite drill raises the premise to 1 even when the alarm is at ½. Keeping “or there is a drill” in the conclusion restores the inference. If the alternative was the alarm itself, we could drop the repetition.

[`Examples.fallback`](../../Philosophy/Logic/Studies/KleeneOrder.lean#L172) · [Record](../../Catalog/logics/studies/results/kleene-order-examples-fallback.json)

## In LP, “smoke or no smoke” and “alarm or no alarm” entail each other. Can we exchange them under negation?

No. Give smoke both signs and the alarm only positive support. LP accepts the negation of the first disjunction and rejects the negation of the second. KO already distinguishes the original disjunctions when smoke is intermediate and the alarm true. Mutual KO entailment always survives negation.

[`Examples.under_negation`](../../Philosophy/Logic/Studies/KleeneOrder.lean#L186) · [Record](../../Catalog/logics/studies/results/kleene-order-examples-under-negation.json)

## Scope

The proofs allow arbitrary sets of premises and one conclusion in the language without truth constants. They test particular rules without claiming a complete proof system.

## Sources and credit

- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#TwoThreTrutValuGapsGlut), §2.2, From two to three truth values: gaps and gluts. João Marcos, Adam Přenosil and Paul Egré give the order definition and trace the name KO to Rivieccio. We express the minimum condition through lower bounds, including when there are no premises.
- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#TrueFalsNeitBoth), §2.3, True, False, Neither, and Both. The authors pose the intersection and the separating inference from a contradiction to an instance of excluded middle. Belnap–Dunn logic here is first-degree entailment (FDE).
- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#InfeBehaLogiConn), §2.5, The inferential behavior of logical connectives. The LP example tests whether mutual entailment survives negation. We prove the corresponding reversal law for single-premise KO inferences.
- [The lattice of super-Belnap logics](https://arxiv.org/pdf/2111.09818#page=12), p. 12, Figure 2 and discussion of KO. Přenosil describes the intersection and gives a rule carrying an extra disjunct on both sides, crediting Rivieccio for the observation. We also test exactly when that disjunct may be dropped from the conclusion.

## Compare

[Strong Kleene logic and its neighbors](logic-manyvalued.md) · [A disputed catalogue entry](catalogue-fde.md) · [Which depot has the parcel?](parcel-lp.md)
