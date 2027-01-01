[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Probability.lean) · [Client tests](../../Tests/StudyProbability.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-probability.json)

# Adams’ probability logic

**How much confidence can a deductively valid argument lose?**

Each ticket in a nonempty finite list has equal probability. Repeating a world increases its weight. An event’s uncertainty is the share of tickets on which it fails.

## Can a valid conclusion fail more often than the sum of its premises’ failure rates?

No. Every ticket that falsifies the conclusion must falsify a premise. Conversely, a single ticket at a counterexample defeats the bound for any invalid argument.

[`entails_iff_bound`](../../Philosophy/Logic/Studies/Probability.lean#L99) · [Record](../../Catalog/logics/studies/results/logic-probability-entails-iff-bound.json)

## If P has probability at least 90% and P → Q at least 80%, what can we infer about Q?

Q has probability at least 70%. The two premises of modus ponens can account for at most 10% and 20% failure respectively.

[`detachment`](../../Philosophy/Logic/Studies/Probability.lean#L119) · [Record](../../Catalog/logics/studies/results/logic-probability-detachment.json)

## Do exact probabilities of 90% and 80% fix the probability of Q?

No. Of ten tickets, seven satisfy both P and Q and two satisfy P alone. On the remaining ticket P is false. Changing Q there moves its probability from 70% to 80% while preserving both premise probabilities.

[`detachment_sharp`](../../Philosophy/Logic/Studies/Probability.lean#L140) · [Record](../../Catalog/logics/studies/results/logic-probability-detachment-sharp.json)

## Scope

This tests truth preservation for Boolean events and finite lists of premises. The conditional here is material implication. The models have finite support and rational weights.

## Sources and credit

- [SEP · Logic and Probability](https://plato.stanford.edu/entries/logic-probability/#AdamProbLogi), §2.2 Adams’ Probability Logic, Theorems 2–3 and the definition of Adams-probabilistic validity. Lorenz Demey, Barteld Kooi and Joshua Sack present Ernest Adams’ uncertainty bound, its connection to classical validity and the earlier work of Patrick Suppes.
- [Probabilistic Inference and the Concept of Total Evidence](https://suppescorpus.stanford.edu/sites/g/files/sbiybj32751/files/media/file/probabilistic_inference_and_the_concept_of_total_evidence_71.pdf), Theorem 2, pp. 54–56. Suppes derives a bound with a common error allowance for the premises and examines when equality is possible. Our detachment example uses two different allowances.

## Compare

[Bayesian inductive support](logic-inductive.md)
