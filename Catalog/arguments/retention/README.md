# Husserl · Retention and the melody

Would knowing which pitch sounds now and which pitches have already sounded suffice to hear the direction of the last step?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Retention/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Retention/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Retention/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Retention.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Earlier phases recede in order](readings/original.json) | Any two melodies that look the same through the channel agree in pitch at every phase through t if and only if the channel keeps every age from zero through t and gives different ages in that range different marks. | [`order_iff`](results/original-order-iff.json) |
| [Just present and past](readings/contrast.json) | Two sequences can give the same first report and current pitch while one ends in a fall and the other in a rise. The second report distinguishes them, although it cannot recover every three-note sequence. | [`three_phases`](results/contrast-three-phases.json) |

## Alternative assumptions

* [Can the present pitch and unordered past reveal a final rise when repetitions are allowed?](readings/alternatives.json)
* [Can a report of the melody determine how its contents recede, even if the music stops?](readings/boundary.json)

## Related arguments

How much of the succession heard in recollection can be transferred from the order of the present act to the order it represents?

* [Pace · Can sample order within the act remain accessible while the final represented rise is lost?](readings/exchange-pace.json)
* [Known · Exactly when is one represented phase recoverable? When can the report settle a final rise?](readings/exchange-known.json)
* [Variable · Does the complete sampled order determine the final represented rise when the map is unknown?](readings/exchange-variable.json)
* [Separate · Does the represented order become identifiable if represented pitches always change between samples of the represented sequence?](readings/exchange-separate.json)
* [Last change · Does each possible last distinct pitch agree even with adjacent repetitions?](readings/exchange-last-change.json)
* [Freshness · Can the last rise be mistaken while the opening, final pitch and whole unordered past agree? What check would exclude that?](readings/exchange-freshness.json)
* [Corroborated · When does agreement in replay settle agreement about the earlier experienced final rise?](readings/exchange-corroborated.json)

## Comparing interpretations

What does the recurrence of a note in two successive short experiences permit one to infer about hearing it again?

Yes licenses the indicated inference about the sampled appearances. Count a fresh sensory presentation of a tone phase once. A later retention can have the same object in a different phase of consciousness. Keep pitch, occurrence, experiential phase and temporal role distinct. No withholds the inference.

| Case | Claim to test | [One middle act](readings/comparison-one-middle-act.json) | [Fresh presentations](readings/comparison-fresh-presentations.json) | [One onset](readings/comparison-one-onset.json) |
| --- | --- | --- | --- | --- |
| A, B, C occur once each. The two directed spans are AB and BC with the very same B occurrence. | One initial sensory hearing of B suffices for the shared occurrence. | [yes](results/comparison-one-middle-act-counting.json) | [no](results/comparison-fresh-presentations-counting.json) | [yes](results/comparison-one-onset-counting.json) |
| As in once. | The two spans require two fresh sensory hearings of their common B. | [no](results/comparison-one-middle-act-counting.json) | [yes](results/comparison-fresh-presentations-counting.json) | [no](results/comparison-one-onset-counting.json) |
| As in once. Ask about the two presentations of B in their respective spans. | The same numerical experiential part presents B in each span. | [yes](results/comparison-one-middle-act-counting.json) | [no](results/comparison-fresh-presentations-counting.json) | [no](results/comparison-one-onset-counting.json) |
| After the loud violin tone there is a new faint sensory aftersound of the same pitch. | The aftersound supplies an additional sensed phase. | [yes](results/comparison-one-middle-act-echo.json) | [yes](results/comparison-fresh-presentations-echo.json) | [yes](results/comparison-one-onset-echo.json) |
| Two consecutive directed spans have the same pitch at the end of one and start of the next. No identity of occurrences is supplied. | They share one occurrence at that pitch. | [no](results/comparison-one-middle-act-separation.json) | [no](results/comparison-fresh-presentations-separation.json) | [no](results/comparison-one-onset-separation.json) |
| Each of AB and BC presents just two successive notes in order and B is one occurrence in an unbroken melody. | Hearing continuity across those spans requires sharing an identical experiencing of B. | [yes](results/comparison-one-middle-act-counting.json) | [no](results/comparison-fresh-presentations-counting.json) | [no](results/comparison-one-onset-counting.json) |
| AB and BC are the only two spans and contain the same B. | A and C must be presented together in a single span. | [no](results/comparison-one-middle-act-chain.json) | [no](results/comparison-fresh-presentations-chain.json) | [no](results/comparison-one-onset-chain.json) |
| Three distinct pitches form one chain of two overlaps. Only symmetric co-presence and the assignment of pitches are supplied. | The direction of the last step is thereby fixed. | [no](results/comparison-one-middle-act-direction.json) | [no](results/comparison-fresh-presentations-direction.json) | [no](results/comparison-one-onset-direction.json) |
| Exactly the above chain. Its terminal occurrence is now identified. | The direction of its final step is fixed. | [yes](results/comparison-one-middle-act-endpoint.json) | [yes](results/comparison-fresh-presentations-endpoint.json) | [yes](results/comparison-one-onset-endpoint.json) |

## Revisiting the inference

**Common ground** — Preserve the identity and age of a single onset through presentations that differ in their phase.

**Assumption under review** — Withdraw the assumption that preserving the onset and its past distance suffices to preserve how it was given at the previous phase.

| Case | Claim to test | [Shared act](readings/revision-shared-act.json) | [Distinct presentations](readings/revision-distinct-presentations.json) | [Connected presentations](readings/revision-connected-presentations.json) |
| --- | --- | --- | --- | --- |
| At the third phase the first tone phase is retained at age two. Its earlier presentation at age one is itself retained as the immediately preceding modification of that same onset. | Credit the representation with preserving both the onset and the intervening retention of that onset. | [no](results/revision-shared-act-archive.json) | [yes](results/revision-distinct-presentations-archive.json) | [yes](results/revision-connected-presentations-tests.json) |
| At the third phase the same onset, age, pitch and present modification are recovered from the onset alone. References all point directly to the original impression. The former retention has dropped out. | Credit the representation with preserving both the onset and the intervening retention of that onset. | [no](results/revision-shared-act-archive.json) | [yes](results/revision-distinct-presentations-archive.json) | [no](results/revision-connected-presentations-tests.json) |

[Proposed reading](readings/reconsideration.json) — For continuity of awareness require the earlier modification itself to be carried forward.

A direct lookup can recover the tone and its age without preserving the previous retention.

**Limit** — Stream identity is supplied. The reconstruction compares discrete representations of continuity.

**Proofs** — [`returned`](results/reconsideration-returned.json)

## Sources

* [Barry Dainton, Temporal Consciousness, Stanford Encyclopedia of Philosophy](../../sources/barry-dainton-temporal-consciousness-stanford-encyclopedia-of-philosophy.json)
* [Barry Dainton, Time, Passage and Immediate Experience (2011)](../../sources/barry-dainton-time-passage-and-immediate-experience-2011.json)
* [Bertrand Russell, On the Experience of Time, The Monist 25](../../sources/bertrand-russell-on-the-experience-of-time-the-monist-25.json)
* [Christoph Hoerl, Husserl, the Absolute Flow, and Temporal Experience](../../sources/christoph-hoerl-husserl-the-absolute-flow-and-temporal-experience.json)
* [Christopher Macann, Four Phenomenological Philosophers](../../sources/christopher-macann-four-phenomenological-philosophers.json)
* [Dan Zahavi, Edmund Husserl, Stanford Encyclopedia of Philosophy](../../sources/dan-zahavi-edmund-husserl-stanford-encyclopedia-of-philosophy.json)
* [Dan Zahavi, Inner (Time-)Consciousness](../../sources/dan-zahavi-inner-time-consciousness.json)
* [Daniele Cassaghi, Retentional direct realism](../../sources/daniele-cassaghi-retentional-direct-realism.json)
* [Edmund Husserl, Vorlesungen zur Phänomenologie des inneren Zeitbewußtseins (1928), Freiburg scan](../../sources/edmund-husserl-vorlesungen-zur-phanomenologie-des-inneren-zeitbewusstseins-1928.json)
* [Shaun Gallagher, Sync-ing in the Stream of Experience](../../sources/shaun-gallagher-sync-ing-in-the-stream-of-experience.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
