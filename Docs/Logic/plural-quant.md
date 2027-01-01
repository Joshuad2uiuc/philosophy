[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Plurality.lean) · [Client tests](../../Tests/StudyPlurality.lean) · [Assumptions](../../Catalog/logics/studies/readings/plural-quant.json)

# Plural quantification and the Geach–Kaplan sentence

**When are there some critics who admire only one another?**

A plural variable ranges over all nonempty collections of individuals, including singletons. Each member must be a critic. Whoever a member admires must be a different member.

## Can one starting critic determine whether a group exists?

Yes, if there is a starting critic from whom every person reached by any finite chain of admiration is a critic who avoids self-admiration. Those people form a group, and any qualifying group provides such a start.

[`Critics.closed_iff_reachable`](../../Philosophy/Logic/Studies/Plurality.lean#L40) · [Record](../../Catalog/logics/studies/results/plural-quant-critics-closed-iff-reachable.json)

## What if a critic admires another critic who admires an outsider?

With just these two critics and one outgoing link each, the first passes a direct check. The second link forces an outsider into the group. Restricting the targets to critics hides that link and changes the answer to yes.

[`Critics.outsider_two_steps`](../../Philosophy/Logic/Studies/Plurality.lean#L59) · [Record](../../Catalog/logics/studies/results/plural-quant-critics-outsider-two-steps.json)

## Does the sentence require anybody to admire someone?

The universal condition admits a lone critic who admires nobody. Requiring every member to admire someone rules out this witness and leaves no qualifying group in the example.

[`Critics.silent_critic`](../../Philosophy/Logic/Studies/Plurality.lean#L83) · [Record](../../Catalog/logics/studies/results/plural-quant-critics-silent-critic.json)

## Scope

Reachability is a test in the surrounding mathematics. This argument settles neither first-order definability nor the ontological commitments of plural quantification.

## Sources and credit

- [SEP · Plural Quantification](https://plato.stanford.edu/entries/plural-quant/#RegiPlurQuan), §1.1, Regimenting plural quantification, formula (3″). Øystein Linnebo gives the plural regimentation of the Geach–Kaplan sentence, with an explicit critic predicate and a prohibition on self-admiration.
- [SEP · Plural Quantification](https://plato.stanford.edu/entries/plural-quant/#TheoPFOPFO), §1.2, The Theories PFO and PFO+, comprehension and (6). Linnebo requires a nonempty witness and permits one member in the standard treatment.
- [Ontological Commitment](https://web.mit.edu/arayo/www/ontcom.pdf), §3.1, Plurals, GKB (plural version). Rayo presents a domain consisting of critics. We compare the effect of omitting admiration directed at outsiders.

## Compare

[Generalized quantifiers and strict majorities](generalized-quantifiers.md) · [Mass expressions and the parts of a sum](logic-massexpress.md)
