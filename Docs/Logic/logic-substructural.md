[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Resources.lean) · [Client tests](../../Tests/StudyResources.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-substructural.json)

# Substructural logics and the Lambek calculus

**When does the order of the premises decide whether the inference works?**

A type denotes a language of words. Combining premises concatenates their words, and consequence is inclusion. Left and right division test what can complete a phrase on each side.

## How does a verb that needs two noun phrases form a sentence?

The verb first takes the object on its right. The resulting phrase accepts the subject on its left. This works for every interpretation of the noun phrase and sentence types.

[`Lambek.transitive_verb`](../../Philosophy/Logic/Studies/Resources.lean#L206) · [Record](../../Catalog/logics/studies/results/logic-substructural-lambek-transitive-verb.json)

## Can we exchange a name with an intransitive verb?

No. Take a language with just the sentence name followed by verb. The verb passes the test for following the name. Reversing the words falls outside that language.

[`Lambek.exchange_fails`](../../Philosophy/Logic/Studies/Resources.lean#L214) · [Record](../../Catalog/logics/studies/results/logic-substructural-lambek-exchange-fails.json)

## Must a modifier of modifiers also modify nouns directly?

Yes if the empty word is available as a modifier. Exclude it and take nouns of length one or at least three. A one-letter word can modify modifiers but fails on a one-letter noun.

[`Lambek.modifier_boundary`](../../Philosophy/Logic/Studies/Resources.lean#L233) · [Record](../../Catalog/logics/studies/results/logic-substructural-lambek-modifier-boundary.json)

## Scope

This associative language model treats one family of substructural inferences. It allows the empty word except in the explicit comparison with restricted division. No general completeness claim is made.

## Sources and credit

- [SEP · Substructural Logics](https://plato.stanford.edu/entries/logic-substructural/#ord), §2.3, The Lambek Calculus. Greg Restall explains Joachim Lambek’s use of ordered string composition and the loss of exchange.
- [SEP · Substructural Logics](https://plato.stanford.edu/entries/logic-substructural/#3), §3, Proof Theory. Restall relates conditional introduction and elimination to residuation, here checked by language inclusion.
- [Infinitary Action Logic with Exponentiation](https://doi.org/10.1016/j.apal.2021.103057), §1, Linguistic introduction. The authors give the two division clauses, the transitive verb type and the modifier problem when the empty word is admitted. The length countermodel here is our construction.

## Compare

[Linear logic](logic-linear.md) · [Relevance logic](logic-relevance.md) · [Connexive logic](logic-connexive.md)
