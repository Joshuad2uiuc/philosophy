# Frege · Informative identity

Can a report of someone’s belief change truth value when we switch between two names for Venus, Morning Star and Evening Star?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/InformativeIdentity/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/InformativeIdentity/Readings.lean) · [Comparison](../../../Philosophy/Arguments/InformativeIdentity/Comparison.lean) · [Revision](../../../Philosophy/Arguments/InformativeIdentity.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The reported thought matters](readings/original.json) | Learning that a and b present the same object rules out at least one admitted assignment if and only if some context yields an accepted statement with one mode and an unaccepted statement with the other. | [`information`](results/original-information.json) |
| [One way of believing suffices](readings/contrast.json) | Substituting either presentation into the given context gives the same verdict on the direct report. | [`direct_substitution`](results/contrast-direct-substitution.json) |

## Alternative assumptions

* [Can every one-name report miss an informative identity?](readings/alternatives.json)
* [What if the observer actually denies that the evening star is lit?](readings/boundary.json)

## Related arguments

Does the same public name determine the thought accepted on every occasion?

* [Opposed · When can the reported assents coexist in some assignment?](readings/exchange-opposed.json)
* [Spelling · Is there any live assignment under a shared interpretation of the two opposed uses?](readings/exchange-spelling.json)
* [Context · What licenses a positive report and substitution of occurrences?](readings/exchange-context.json)
* [Person · Does agreement on musicality force interchangeability?](readings/exchange-person.json)
* [Object · Can a direct conjunction be reported even though no single occurrence supports both halves?](readings/exchange-object.json)

## Comparing interpretations

Does the evidence entail that the observer lacks any belief of this object that it has the indicated property?

A yes excludes an affirmative belief under every adequate representative in every completion consistent with the information given. Adopt Kaplan’s conditions for representation. Distinguish this negative verdict from affirmative belief of the contrary. A subject with no adequate representative cannot have the specified belief on this interpretation.

| Case | Claim to test | [Indexed report](readings/comparison-indexed-report.json) | [Expansive export](readings/comparison-expansive-export.json) | [Representative export](readings/comparison-representative-export.json) |
| --- | --- | --- | --- | --- |
| The observer accepts illumination under morning and withholds it under evening. Both names adequately represent Venus. | The observer has no belief of Venus that it is illuminated. | [yes](results/comparison-indexed-report-initial.json) | [no](results/comparison-expansive-export-initial.json) | [no](results/comparison-representative-export-restricted.json) |
| The only adequate presentations are morning and evening. The observer suspends about both. | The observer has no belief of Venus that it is illuminated. | [yes](results/comparison-indexed-report-initial.json) | [yes](results/comparison-expansive-export-initial.json) | [yes](results/comparison-representative-export-restricted.json) |
| Both names are adequate. We know only that the observer withholds under evening. | The observer has no belief of Venus that it is illuminated. | [yes](results/comparison-indexed-report-initial.json) | [no](results/comparison-expansive-export-initial.json) | [no](results/comparison-representative-export-restricted.json) |
| Both names are adequate and exhaust the possibilities. We know the observer withholds under evening and uses the names interchangeably for this question. | The observer has no belief of Venus that it is illuminated. | [yes](results/comparison-indexed-report-initial.json) | [yes](results/comparison-expansive-export-initial.json) | [yes](results/comparison-representative-export-restricted.json) |
| The hat and beach descriptions both represent Ortcutt. Ralph takes the first man for a spy, the second for an innocent. | Ralph has no belief of Ortcutt that he is a spy. | [yes](results/comparison-indexed-report-initial.json) | [no](results/comparison-expansive-export-initial.json) | [no](results/comparison-representative-export-restricted.json) |
| The unique shortest spy is picked out only by that description in Ralph’s thinking. Ralph accepts that the shortest spy is a spy, with no identifying connection to the individual. | Ralph has no belief of that man that he is a spy. | [no](results/comparison-indexed-report-initial.json) | [no](results/comparison-expansive-export-initial.json) | [yes](results/comparison-representative-export-restricted.json) |
| Ralph correctly identifies an individual through a description resulting from a genuine but thin first glimpse. That is his sole description, and he takes the man to be a spy. The description falls below the hypothesized vividness threshold. | Ralph has no belief of this man that he is a spy. | [no](results/comparison-indexed-report-initial.json) | [no](results/comparison-expansive-export-initial.json) | [yes](results/comparison-representative-export-restricted.json) |
| The same source now supplies enough detail for a vivid description that identifies that man. He is still judged to be a spy. | Ralph has no belief of this man that he is a spy. | [no](results/comparison-indexed-report-initial.json) | [no](results/comparison-expansive-export-initial.json) | [no](results/comparison-representative-export-restricted.json) |

## Revisiting the inference

**Common ground** — Withholding licenses an object-wide negative only when all eligible routes to assent are excluded.

**Assumption under review** — Every hearer inherits the reporter’s identification of two uses.

| Case | Claim to test | [Indexed report](readings/revision-indexed-report.json) | [Shared representatives](readings/revision-shared-representatives.json) | [Recipient’s representatives](readings/revision-recipients-representatives.json) |
| --- | --- | --- | --- | --- |
| Peter identifies Lauben as the earlier speaker. Lingens shares Peter’s understanding of the name and himself coordinates his responses to the named doctor and that speaker. He withholds assent to the named report. These two presentations exhaust his representatives. | Conclude Lingens lacks a belief of the man that he is wounded. | [yes](results/revision-indexed-report-old.json) | [yes](results/revision-shared-representatives-old.json) | [yes](results/revision-recipients-representatives-reception.json) |
| Peter still identifies the earlier speaker and Lingens understands the name as Peter does. Lingens still withholds assent to the named report. He fails to recognize that the speaker was the named man. Both presentations remain adequate and exhaustive. | Conclude Lingens lacks that belief of the man. | [yes](results/revision-indexed-report-old.json) | [yes](results/revision-shared-representatives-old.json) | [no](results/revision-recipients-representatives-reception.json) |

[Proposed reading](readings/reconsideration.json) — Use the listener’s own response classes and representatives to assess whether withholding rules out belief of the object.

Agreement about a name leaves open assent under an earlier encounter. Coordinating both responses makes withholding cover both.

**Limit** — Assumes exhaustiveness and free completion on uncovered response classes. Recognizing identity need not itself coordinate judgment.

**Proofs** — [`export_iff`](results/reconsideration-export-iff.json) · [`restores`](results/reconsideration-restores.json)

## Sources

* [David Kaplan, Quantifying In (1968)](../../sources/david-kaplan-quantifying-in-1968.json)
* [Gottlob Frege, The Thought, A Logical Inquiry](../../sources/gottlob-frege-the-thought-a-logical-inquiry.json)
* [Gottlob Frege, Über Sinn und Bedeutung (1892)](../../sources/gottlob-frege-uber-sinn-und-bedeutung-1892.json)
* [Maciej Tarnowski and Maciej Głowacki, Words on Kripke’s Puzzle](../../sources/maciej-tarnowski-and-maciej-gowacki-words-on-kripkes-puzzle.json)
* [Nathan Salmon, Reflexivity (1986)](../../sources/nathan-salmon-reflexivity-1986.json)
* [Saul Kripke, A Puzzle About Belief](../../sources/saul-kripke-a-puzzle-about-belief.json)
* [Susanne Bobzien, The Indexicality of ‘I’, Recalibrating Frege’s Lauben Passage](../../sources/susanne-bobzien-the-indexicality-of-i-recalibrating-freges-lauben-passage.json)
* [W. V. Quine, Quantifiers and Propositional Attitudes (1956)](../../sources/w-v-quine-quantifiers-and-propositional-attitudes-1956.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
