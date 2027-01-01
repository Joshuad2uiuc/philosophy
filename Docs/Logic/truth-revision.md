[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Truth.lean) · [Client tests](../../Tests/StudyTruth.lean) · [Assumptions](../../Catalog/logics/studies/readings/truth-revision.json)

# Gupta and Belnap’s revision theory of truth

**What happens if we keep revising two-valued guesses about the same self-referential sentences?**

Start from any assignment of true or false to the named sentences. Simultaneously reevaluate their bodies by classical logic. At the first limit, retain every answer that eventually stays constant. A sentence that keeps switching can receive either answer there.

## What can we assign the Liar at the first limit if snow is falling?

The Liar reverses at every finite revision. Either value is allowed at the first limit and flips at the next step. For a fixed starting hypothesis, the other four sentences have forced values at that limit.

[`Sentences.first_limit`](../../Philosophy/Logic/Studies/Truth.lean#L261) · [Record](../../Catalog/logics/studies/results/truth-revision-sentences-first-limit.json)

## Does every starting guess eventually give the same answer for the Truth Teller?

No. Each run preserves its first guess at every finite step. The two possible starting values therefore give two different stable answers.

[`Sentences.teller_persists`](../../Philosophy/Logic/Studies/Truth.lean#L223) · [Record](../../Catalog/logics/studies/results/truth-revision-sentences-teller-persists.json)

## Does agreement across all classical revisions guarantee a value at a Strong Kleene fixed point?

No. The claim that the Liar is true or is not true becomes true at the first revision from every hypothesis. It remains undecided at every Strong Kleene fixed point of the very same system.

[`Sentences.excluded_middle`](../../Philosophy/Logic/Studies/Truth.lean#L239) · [Record](../../Catalog/logics/studies/results/truth-revision-sentences-excluded-middle.json)

## General result

Any value reached at a finite stage from the empty assignment persists from that stage on in every two-valued revision run.

[`grounded_settles`](../../Philosophy/Logic/Studies/Truth.lean#L123) · [Record](../../Catalog/logics/studies/results/truth-revision-grounded-settles.json)

## Scope

The results cover finite iterations, the first limit and its next step. They leave open later limit stages and do not establish validity in any full transfinite revision theory.

## Sources and credit

- [SEP · The Revision Theory of Truth](https://plato.stanford.edu/entries/truth-revision/#RevRul), §3.1, Revision rules, Definition 3.2. Philip Kremer and Edoardo Rivello present the classical reevaluation rule. They credit Hans Herzberger and Anil Gupta with independent origins of revision theory.
- [SEP · The Revision Theory of Truth](https://plato.stanford.edu/entries/truth-revision/#RevSeq), §3.2, Revision sequences, Examples 3.4–3.5. The authors explain Gupta and Nuel Belnap’s freedom at a limit for sentences that do not stabilize. The examples here use a smaller propositional language.
- [SEP · The Revision Theory of Truth](https://plato.stanford.edu/entries/truth-revision/#SupSem), §4.5, The supervenience of semantics, example (11). Kremer and Rivello compare the Truth Teller in three-valued interpretations and classical revision sequences.
- [Conditionals in Theories of Truth](https://doi.org/10.1007/s10992-015-9393-3), §3.1, Revision theory of definitions, author manuscript pp. 9–10 · [manuscript](https://philarchive.org/archive/GUPCIT). The authors specify successor revision and coherence at limits for circular definitions. We use these features without introducing their new conditionals.

## Compare

[The Liar and the truth teller](liar-lp.md) · [Kripke’s Strong Kleene fixed points](kripke-truth.md)
