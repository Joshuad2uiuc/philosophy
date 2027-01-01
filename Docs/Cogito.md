# Descartes and the present thinker

[Lean modules](../Philosophy/Arguments/Cogito/All.lean) · [Readings](../Catalog/arguments/cogito/readings/) · [Selected results](../Catalog/arguments/cogito/results/) · [Sources](../Catalog/arguments/cogito/sources/)

A recording plays the words *I exist*. It carries my name. What would change if I were consciously saying those words now?

In [Meditation II, AT VII 25–29](https://www.gutenberg.org/files/23306/23306-h/23306-h.htm#:~:text=Quandiu%20autem), the meditator’s certainty lasts while he thinks. Even being deceived supplies a thought. The recording is a constructed test of what the present act contributes. AT references use volume and page in the Adam–Tannery edition. The Early Modern Texts links below lead to Jonathan Bennett’s adaptations.

## Start with an act

In [Descartes.lean](../Philosophy/Arguments/Cogito/Descartes.lean), under `Philosophy.Arguments.Cogito.Cartesian`, a point selects a world, time, episode and candidate for “I”. Selecting a candidate does not put that person in the domain of existing individuals. `Mine` requires an episode of the right kind actually attributed to the candidate. `Grounded` adds the contested link from such an attribution to the person’s existence at that time. `token_existence` combines the two.

| Proposed evidence | What follows under the stated link | Test |
| --- | --- | --- |
| A thought with an agent | Some thinker exists. A change of perspective can put someone else at the center. | [Access](../Philosophy/Arguments/Cogito/Access.lean), `anonymous` and `wrong_center` |
| Words bearing my name | A playback can carry them, leaving my existence unsettled. | [Descartes](../Philosophy/Arguments/Cogito/Descartes.lean), `Tests.playback_gap` |
| My conscious denial of my existence | The act makes its content false. A denial about someone else can be true. | [Performance](../Catalog/arguments/cogito/readings/performance.json), `defeats` and `Tests.denial_contrast` |
| My seeming to walk | The experience requires a thinker even when bodily walking is absent. | [Reasoning](../Philosophy/Arguments/Cogito/Reasoning.lean), `walking_contrast` |

[Hintikka](https://doi.org/10.2307/2183678) provides the performative challenge. In this model the affirmative and negative tests for every proposed text are equivalent to grounding conceptions and conscious avowals. The [general inference](../Catalog/arguments/cogito/readings/inference.json) covers sensations too. `Tests.performance_weaker` puts a sensation outside the reflective guarantee. [FiniteCues](../Philosophy/Arguments/Cogito/FiniteCues.lean) separately tests a proposal to infer ownership from observations. Who actually owns the act remains a substantive question.

What if we quantify only over subjects already counted as existing? The [empty-domain test](Premises.md#the-restricted-cogito) shows why that restriction leaves the key inference open.

## Is the subject a substance?

[Hobbes and Descartes, Third Objections and Replies, pp. 42–44](https://earlymoderntexts.com/assets/pdfs/descartes1642.pdf#page=44) distinguish an activity, its subject and the nature of that subject. [Attribution](../Philosophy/Arguments/Cogito/Attribution.lean) compares six answers. Start by requiring [existence alone](../Catalog/arguments/cogito/readings/bare-existence.json). Now suppose two people are proposed as subjects of one act. The condition that [some candidate is a substance](../Catalog/arguments/cogito/readings/some-bearer.json) can be satisfied by the other candidate.

Two repairs work. Require [each genuine attribution](../Catalog/arguments/cogito/readings/each-bearer.json) to concern a substantial subject, or combine the existential condition with [a sole candidate](../Catalog/arguments/cogito/readings/sole-bearer.json). Uniqueness can exceed what is needed. Give both candidates separate, unambiguous thoughts at the same time. Each is now covered even though the first act remains ambiguous. See `joint`, `at_occasion` and the stricter deletion test `isolate`. A further rule can require [materiality](../Catalog/arguments/cogito/readings/material-subject.json) or [immateriality](../Catalog/arguments/cogito/readings/immaterial-subject.json). Neither follows from the repairs. [Meditation VI](https://earlymoderntexts.com/assets/pdfs/descartes1641.pdf#page=30) offers a later argument for real distinction.

## What can one act teach?

The [Second Replies, AT VII 140](https://fr.wikisource.org/wiki/Page:%C5%92uvres_de_Descartes,_%C3%A9d._Cousin,_tome_I.djvu/433) let the particular teach the general principle. [Principles I.9–11](https://earlymoderntexts.com/assets/pdfs/descartes1644part1.pdf#page=4) already requires an understanding of the impossibility of thinking without existing. The [tacit reading](../Catalog/arguments/cogito/readings/tacit-grasp.json) separates a background constraint, explicit assent and citation. `Reasoning.ledger_test` allows direct inspection with either status of the explicit entry. The requirement of an entry for citation is stipulated.

[Instruction](../Philosophy/Arguments/Cogito/Instruction.lean) asks what it would take to learn the rule across rival assignments of existence. With a fixed scene, `teaches` requires the trials to cover each thinker at each thinking time and world. A judgment can cover a simultaneous sensation by accident. Remove the judgment, and a rule limited to reflective acts misses the remaining thinker. See `nearest` and `exact_scope`. Whether the meditator can perform such trials remains open.

## Change the date

- **Past.** [Frankfurt](https://assets.cambridge.org/97805216/33956/excerpt/9780521633956_excerpt.pdf#page=7) presses the past tense. An earlier act of mine entails existence then. A current recollection can mislead. In [Recollection](../Philosophy/Arguments/Cogito/Recollection.lean) my description is (0,0). Someone marked (0,1) matches its first half and someone marked (1,0) matches its second. Both reports can be true although neither person is me. Conversely, `settles_without_identification` establishes past existence without settling which act was mine.
- **Future.** The [letter to Arnauld of 4 June 1648](https://earlymoderntexts.com/assets/pdfs/descartes1619.pdf#page=222) links an existing mind with actual thought while allowing cessation. [TemporalEvidence](../Philosophy/Arguments/Cogito/TemporalEvidence.lean) rules out silent survival under this stronger premise. Survival with thought and cessation remain possible. [Time](../Philosophy/Arguments/Cogito/Time.lean) exposes the additional causal and awareness premises needed for the preservation argument of Meditation III.
- **Attention.** [Certainty](../Philosophy/Arguments/Cogito/Certainty.lean) distinguishes a lapse during a first proof of divine nondeception from a lapse after its conclusion has been retained. On the finite warrant rules, recollections requiring this very guarantee cannot supply it unaided. `guarantee_iff` requires independent warrant or one route with every ground directly available. `retention` tests later use of the triangle demonstration. The adequacy of Descartes’s actual proof remains open.

[Network](../Philosophy/Arguments/Cogito/Network.lean) checks the readings together. A later feeling can support the preservation inference only if the operative rule covers sensation. An [infant’s awareness of pain](../Catalog/arguments/cogito/readings/infant.json) can coexist with later forgetting. An explicit judgment of existence remains open in that comparison. These results test the specified assumptions. Codex assisted with the Lean proofs, catalog and source review. Independent human review remains open.
