# Lewis · Counterparts and accidental properties

Could the same hand have five fingers in one possible world and six in another?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Counterparts/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Counterparts/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Counterparts/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Counterparts.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A hand shared by worlds](readings/original.json) | A single assignment of properties to objects fits every occurrence of each object if and only if no object has a property in one world and lacks it in another world in which it also occurs. | [`identity_iff`](results/original-identity-iff.json) |
| [Resemblance across worlds](readings/contrast.json) | For every such formula, world and individual, the original evaluation agrees with the counterpart evaluation at the corresponding copy. | [`translation`](results/contrast-translation.json) |

## Alternative assumptions

* [Can a fixed modal vocabulary detect a second twin as a counterpart?](readings/alternatives.json)
* [When can a counterpart still represent someone once a second person is named?](readings/boundary.json)

## Related arguments

If personal and bodily representation agree about Humphrey here, may we combine their links when judging what he could have been like?

* [Distinct · Can one source have different unique representatives in one world?](readings/exchange-distinct.json)
* [Fixed · Can five be accidental under one respect alone?](readings/exchange-fixed.json)
* [Pooled · Do combined links preserve the claims made under each respect?](readings/exchange-pooled.json)
* [Everywhere · Do combined links preserve the claims made under each respect?](readings/exchange-everywhere.json)

## Comparing interpretations

Does this variation supply a counterexample to treating the indicated feature as intrinsic?

Yes means a violation displayed by the data if the indicated comparison is legitimate. It diagnoses a conflict in the supposition where intrinsicness is granted. No means the evidence shows no violation. Use Yablo §XIX generic agreement on the tested feature at the same material portion, including coincidents. Posited changes of a categorical feature are challenges to this test, not assertions of physically coherent cases.

| Case | Claim to test | [Same bearer](readings/comparison-same-bearer.json) | [Generic agreement](readings/comparison-generic-agreement.json) | [Specific concurrence](readings/comparison-specific-concurrence.json) |
| --- | --- | --- | --- | --- |
| The same whole hand with unchanged material arrangement in a world and an enlargement. Assign five fingers in one and six in the other. | Diagnose a conflict with an intrinsic count. | [yes](results/comparison-same-bearer-early.json) | [yes](results/comparison-generic-agreement-generic-tests.json) | [yes](results/comparison-specific-concurrence-specific-tests.json) |
| A single bearer remains alone at its portion. Adding a taller neighbor changes whether he is tallest. | Find a violation for being tallest. | [yes](results/comparison-same-bearer-early.json) | [yes](results/comparison-generic-agreement-generic-tests.json) | [yes](results/comparison-specific-concurrence-specific-tests.json) |
| Two reports name different counts for the same solitary hand at its portion. The actual count stays five. | Find a violation for actual count. | [no](results/comparison-same-bearer-early.json) | [no](results/comparison-generic-agreement-generic-tests.json) | [no](results/comparison-specific-concurrence-specific-tests.json) |
| Two distinct hands have different counts. They share no portion. They are modal counterparts only. | Find a violation for count. | [no](results/comparison-same-bearer-early.json) | [no](results/comparison-generic-agreement-generic-tests.json) | [no](results/comparison-specific-concurrence-specific-tests.json) |
| Extension by an evolutionary past displaces Floppy. Every old occupant at her portion was at the end of no evolutionary line. Every new one has an evolutionary predecessor. | Find a violation for non-evolved origin. | [no](results/comparison-same-bearer-early.json) | [yes](results/comparison-generic-agreement-generic-tests.json) | [yes](results/comparison-specific-concurrence-specific-tests.json) |
| One portion constitutes a statue and its wax. Both are so shaped at both assessments. | Find a violation for the given shape. | [no](results/comparison-same-bearer-early.json) | [no](results/comparison-generic-agreement-generic-tests.json) | [no](results/comparison-specific-concurrence-specific-tests.json) |
| The statue is essentially so shaped and the wax only accidentally. Both statuses persist at the one portion. | Find a violation for being essentially so shaped. | [no](results/comparison-same-bearer-early.json) | [yes](results/comparison-generic-agreement-generic-tests.json) | [no](results/comparison-specific-concurrence-specific-tests.json) |
| Both statuses are present at the first portion. In an enlargement, all occupants there are essentially so shaped. | Find a violation for being essentially so shaped. | [no](results/comparison-same-bearer-early.json) | [yes](results/comparison-generic-agreement-generic-tests.json) | [yes](results/comparison-specific-concurrence-specific-tests.json) |
| Occupants carrying each status are replaced by new ones. Both statuses remain represented at the same portion. | Find a violation for being essentially so shaped. | [no](results/comparison-same-bearer-early.json) | [yes](results/comparison-generic-agreement-generic-tests.json) | [no](results/comparison-specific-concurrence-specific-tests.json) |

## Revisiting the inference

**Common ground** — Treat variation in a candidate intrinsic feature across internally matching wholes as adverse evidence.

**Assumption under review** — Withdraw the assumption that comparable occurrences must share a material portion. Allow distinct particles in separate systems.

| Case | Claim to test | [Every occupant](readings/revision-every-occupant.json) | [Matching sign](readings/revision-matching-sign.json) | [Matching structure](readings/revision-matching-structure.json) |
| --- | --- | --- | --- | --- |
| A two-particle whole and another elsewhere have corresponding electron and proton with equal separation. Otherwise all internal structure agrees. Only the second whole has an outside neighbor. | Count this pair as a violation of the proposed intrinsicness of being unaccompanied. | [no](results/revision-every-occupant-raw.json) | [no](results/revision-matching-sign-raw-range.json) | [yes](results/revision-matching-structure-probes.json) |
| Each component still has its duplicate and only the second whole has an outside neighbor, but the separation within the second pair has changed. | Count this pair as a violation of the proposed intrinsicness of being unaccompanied. | [no](results/revision-every-occupant-raw.json) | [no](results/revision-matching-sign-raw-range.json) | [no](results/revision-matching-structure-probes.json) |

[Proposed reading](readings/reconsideration.json) — Use preservation of the complete specified internal structure as the comparison for duplicates.

Changing a neighbor exposes variation between duplicates only when their internal distances match here.

**Limit** — Other basic relations may defeat the proposed matching. The inventory is stipulated.

**Proofs** — [`raw_range`](results/reconsideration-raw-range.json) · [`returned`](results/reconsideration-returned.json)

## Sources

* [David Lewis, Counterpart Theory and Quantified Modal Logic (1968)](../../sources/david-lewis-counterpart-theory-and-quantified-modal-logic-1968.json)
* [David Lewis, Counterparts of Persons and Their Bodies](../../sources/david-lewis-counterparts-of-persons-and-their-bodies.json)
* [David Lewis, On the Plurality of Worlds (1986)](../../sources/david-lewis-on-the-plurality-of-worlds-1986.json)
* [Ned Hall, Brian Rabern and Wolfgang Schwarz, David Lewis’s Metaphysics, Stanford Encyclopedia of Philosophy](../../sources/ned-hall-brian-rabern-and-wolfgang-schwarz-david-lewiss-metaphysics-stanford.json)
* [Penelope Mackie and Mark Jago, Transworld Identity, Stanford Encyclopedia of Philosophy](../../sources/penelope-mackie-and-mark-jago-transworld-identity-stanford-encyclopedia-of.json)
* [Stephen Yablo, Intrinsicness](../../sources/stephen-yablo-intrinsicness.json)
* [Theodore Sider, Naturalness, Intrinsicality, and Duplication, doctoral dissertation (1993)](../../sources/theodore-sider-naturalness-intrinsicality-and-duplication-doctoral-dissertation-1993.json)
* [Wolfgang Schwarz, Taming Counterpart Semantics (2023 draft)](../../sources/wolfgang-schwarz-taming-counterpart-semantics-2023-draft.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
