[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Truth.lean) · [Client tests](../../Tests/StudyTruth.lean) · [Assumptions](../../Catalog/logics/studies/readings/kripke-truth.json)

# Kripke’s Strong Kleene fixed points

**Can a sentence about its own truth receive a value without introducing a contradiction?**

Named sentences refer to ground facts and to the truth of other named sentences, including themselves. Begin with every truth ascription undecided. Each Strong Kleene step reevaluates all sentence bodies. The least fixed point contains only information forced by this process.

## Could the Liar, which denies its own truth, become true or false at some other fixed point?

No. Its value must equal its own negation. Once simultaneous truth and falsity are excluded, the only remaining possibility is a gap.

[`Sentences.liar_gap`](../../Philosophy/Logic/Studies/Truth.lean#L168) · [Record](../../Catalog/logics/studies/results/kripke-truth-sentences-liar-gap.json)

## Does the Truth Teller, which affirms its own truth, have the same problem?

The empty start leaves it undecided at every finite stage. Other fixed points assign it true or false. Its self-affirmation allows either value without deciding between them.

[`Sentences.teller_choices`](../../Philosophy/Logic/Studies/Truth.lean#L178) · [Record](../../Catalog/logics/studies/results/kripke-truth-sentences-teller-choices.json)

## Can we settle a report saying that either the snow claim or the Liar is true?

If snow is falling, the first step settles the snow claim and the second settles the report as true. If the snow claim is false, the report stays undecided in every fixed point.

[`Sentences.weather`](../../Philosophy/Logic/Studies/Truth.lean#L198) · [Record](../../Catalog/logics/studies/results/kripke-truth-sentences-weather.json)

## Scope

The five-sentence system reaches its least fixed point in two steps. The language has no quantifiers or internal coding of sentences. Other valuation schemes can give different answers.

## Sources and credit

- [SEP · Liar Paradox](https://plato.stanford.edu/entries/liar-paradox/#Paracomp), §4.1.1, Paracomplete, subsection on Kripke’s theory. Jc Beall, Michael Glanzberg and Ellie Ripley explain the partial extension and anti-extension of truth and iteration from the empty assignment.
- [Outline of a Theory of Truth](https://files.commons.gc.cuny.edu/wp-content/blogs.dir/1358/files/2019/04/Outline-of-a-Theory-of-Truth.pdf), pp. 703–709, construction of the least fixed point and the definitions of groundedness and paradoxicality. Kripke distinguishes absence of a value at the smallest fixed point from absence of a value at every fixed point. The snow example is our application.

## Compare

[The Liar and the truth teller](liar-lp.md) · [Gupta and Belnap’s revision theory of truth](truth-revision.md)
