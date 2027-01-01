[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Probability.lean) · [Client tests](../../Tests/StudyProbability.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-inductive.json)

# Bayesian inductive support

**When does learning evidence raise the probability of a hypothesis?**

Finite ticket counts supply exact prior and conditional probabilities. The hypothesis and its complement exhaust the possibilities. Confirmation means a strict increase over the prior.

## How can we tell whether a result favors a hypothesis before calculating the posterior?

For two alternatives with positive priors, a possible result raises the hypothesis’s probability exactly when that result is more likely under the hypothesis than under its rival.

[`confirmation_iff`](../../Philosophy/Logic/Studies/Probability.lean#L160) · [Record](../../Catalog/logics/studies/results/logic-inductive-confirmation-iff.json)

## One of four equally likely urns has two white balls out of three. The others each have one. Does a white draw make the first urn the more likely alternative?

It raises the first urn’s probability from 1/4 to 2/5. The draw is twice as likely under that hypothesis, yet the other three urns together still have probability 3/5.

[`Urn.first_draw`](../../Philosophy/Logic/Studies/Probability.lean#L206) · [Record](../../Catalog/logics/studies/results/logic-inductive-urn-first-draw.json)

## Does recording white twice put the probability of the two-white-ball urn above half?

Two independent draws with replacement from the selected urn raise it to 4/7. Copying the first draw leaves it at 2/5. Each record taken separately has the same likelihoods in both experiments.

[`Urn.fresh_or_copy`](../../Philosophy/Logic/Studies/Probability.lean#L216) · [Record](../../Catalog/logics/studies/results/logic-inductive-urn-fresh-or-copy.json)

## Scope

The test compares two alternatives at fixed background assumptions. Conditioning requires positive evidence probability. The examples stipulate the urn frequencies and sampling procedure.

## Sources and credit

- [SEP · Inductive Logic](https://plato.stanford.edu/entries/logic-inductive/#Rule-RB), §1.4 Inference Rule RB, the ratio form of Bayes’ theorem. James Hawthorne relates posterior odds to prior odds and the likelihood ratio. We compare likelihoods directly for complementary alternatives, including a possible zero likelihood on one side.
- [Probabilistic Inference and the Concept of Total Evidence](https://suppescorpus.stanford.edu/sites/g/files/sbiybj32751/files/media/file/probabilistic_inference_and_the_concept_of_total_evidence_71.pdf), Urn example, pp. 56–57, equation (10). Suppes considers two hypotheses about urn composition and two draws with replacement. We choose the numbers and add the comparison with a copied observation.

## Compare

[Adams’ probability logic](logic-probability.md)
