# Searle · The Chinese Room

If the person who memorizes the entire procedure understands no Chinese, whose understanding does that rule out?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/ChineseRoom/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/ChineseRoom/Readings.lean) · [Comparison](../../../Philosophy/Arguments/ChineseRoom/Comparison.lean) · [Revision](../../../Philosophy/Arguments/ChineseRoom.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Bring the room inside](readings/original.json) | No attribution of understanding can respect all arrows, exclude the speaker and include at least one eligible role for each running implementation. This holds if and only if some running implementation has a directed path from each of its eligible roles to the speaker. | [`transfer_iff`](results/original-transfer-iff.json) |
| [A mind unknown to the operator](readings/contrast.json) | The operator’s lack of understanding refutes sufficiency when only the ledger system in one case and the memorized process in the other qualify. It leaves sufficiency open if a separate virtual subject also qualifies in both. | [`virtual_reply`](results/contrast-virtual-reply.json) |

## Alternative assumptions

* [Does a bare room count against a claim about a cognitively richer program?](readings/alternatives.json)
* [Can the same Chinese dialogue conceal loss of an instruction that guided another action before memorization?](readings/boundary.json)

## Related arguments

Does a causal link to a camera change what the operator’s ignorance rules out?

* [Internal · Does denial defeat the Whole guarantee?](readings/exchange-internal.json)
* [Coupling · Does requiring possible recovery of the event defeat Whole?](readings/exchange-coupling.json)
* [Installed · Does the objection survive requiring actual recovery?](readings/exchange-installed.json)
* [Limited · Does denial defeat the guarantee on passing routes?](readings/exchange-limited.json)
* [Manual scope · Exactly which scopes allow denial to defeat Whole?](readings/exchange-manual-scope.json)
* [Messenger · Does a reliable report suffice for recovery independent of the assertion?](readings/exchange-messenger.json)

## Comparing interpretations

When does a realization of the formal procedure establish a counterexample to understanding by the indicated subject?

For a refutation or inability claim, yes requires forced failure. For an explicitly modal possibility probe, yes requires at least one compatible case of loss. A no withholds the indicated inference. Searle leaves nonbiological power empirical. Its absence excludes understanding only when independently required.

| Case | Claim to test | [Material restriction](readings/comparison-material-restriction.json) | [Component preservation](readings/comparison-component-preservation.json) | [Necessary power](readings/comparison-necessary-power.json) |
| --- | --- | --- | --- | --- |
| The operator realizes the program, lacks Chinese and memorizes every entry without learning the meanings. | Refute a guarantee for the operator himself. | [yes](results/comparison-material-restriction-denials.json) | [yes](results/comparison-component-preservation-denials.json) | [yes](results/comparison-necessary-power-denials.json) |
| Same operator. The only other eligible subject is the executing system. No implication from system understanding to operator understanding is granted. | Refute a guarantee that someone eligible understands. | [no](results/comparison-material-restriction-denials.json) | [no](results/comparison-component-preservation-denials.json) | [no](results/comparison-necessary-power-denials.json) |
| Same implementation, but any understanding by the only other eligible subject entails understanding by the operator. | Refute the existential guarantee. | [yes](results/comparison-material-restriction-denials.json) | [yes](results/comparison-component-preservation-denials.json) | [yes](results/comparison-necessary-power-denials.json) |
| The ordinary system would pass understanding to the operator. An additional eligible virtual subject need not. | Refute the existential guarantee. | [no](results/comparison-material-restriction-denials.json) | [no](results/comparison-component-preservation-denials.json) | [no](results/comparison-necessary-power-denials.json) |
| A replacement system realizes the program but independently lacks a power stipulated necessary for understanding, for every eligible subject. | Refute the existential guarantee. | [yes](results/comparison-material-restriction-missing.json) | [yes](results/comparison-component-preservation-missing.json) | [yes](results/comparison-necessary-power-missing.json) |
| An artificial replacement realizes the program. Nothing is known about its powers or actual understanding. | Infer that the replacement cannot understand. | [yes](results/comparison-material-restriction-silicon.json) | [no](results/comparison-component-preservation-silicon.json) | [no](results/comparison-necessary-power-silicon.json) |
| The original competent speaker is replaced. Public answers are preserved while internal organization may change. | It remains possible that the replacement has lost understanding. | [yes](results/comparison-material-restriction-transcript.json) | [yes](results/comparison-component-preservation-transcript.json) | [yes](results/comparison-necessary-power-transcript.json) |
| Replace every unit of an originally competent system, preserving each complete functional transition, interconnection and environment. Further powers remain unspecified. | It remains possible that the replacement has lost understanding. | [yes](results/comparison-material-restriction-units.json) | [no](results/comparison-component-preservation-units.json) | [yes](results/comparison-necessary-power-units.json) |
| As in units, now explicitly preserve a complete jointly sufficient basis of the original speaker’s understanding. | It remains possible that the replacement has lost understanding. | [invalid](results/comparison-material-restriction-basis.json) | [no](results/comparison-component-preservation-basis.json) | [no](results/comparison-necessary-power-basis.json) |

## Revisiting the inference

**Common ground** — Preserving the relevant causal organization of a competent original can license transfer to the system under the functionalist proposal. Require the same correspondence at every use of a state.

**Assumption under review** — Withdraw the requirement that a replacement use the original internal state labels. Add a second consumer of the internal signal.

| Case | Claim to test | [Literal component match](readings/revision-literal-component-match.json) | [Necessary power](readings/revision-necessary-power.json) | [Common code](readings/revision-common-code.json) |
| --- | --- | --- | --- | --- |
| Use the inherited competent original with a second internal consumer that copies the unit bit to a fixed interface. The replacement inverts the unit bit. Both the reply stage and second consumer decode it by inversion. Grant the necessary power but no independent sufficient basis. | Transfer the original understanding to the system. | [no](results/revision-literal-component-match-previous.json) | [no](results/revision-necessary-power-previous.json) | [yes](results/revision-common-code-cases-checked.json) |
| Keep the same inversion of the unit and reply stage. The second consumer still copies the bit without decoding. Its output labels are fixed. | Transfer the original understanding to the system. | [no](results/revision-literal-component-match-previous.json) | [no](results/revision-necessary-power-previous.json) | [no](results/revision-common-code-cases-checked.json) |

[Proposed reading](readings/reconsideration.json) — Preserve every transition up to a single invertible internal coding with external interfaces fixed.

A coordinated inversion can transfer understanding under the functional proposal. A partial inversion leaves it open.

**Limit** — The model grants the functional transfer premise for known originals. It tests one binary internal signal.

**Proofs** — [`previous`](results/reconsideration-previous.json) · [`script`](results/reconsideration-script.json)

## Sources

* [Aaron Sloman and Monica Croucher, How to Turn an Information Processor into an Understander, 1980](../../sources/aaron-sloman-and-monica-croucher-how-to-turn-an-information-processor-into-an.json)
* [David Chalmers, A Computational Foundation for the Study of Cognition](../../sources/david-chalmers-a-computational-foundation-for-the-study-of-cognition.json)
* [David Chalmers, On Implementing a Computation](../../sources/david-chalmers-on-implementing-a-computation.json)
* [Jerry A. Fodor, Searle on What Only Brains Can Do, 1980](../../sources/jerry-a-fodor-searle-on-what-only-brains-can-do-1980.json)
* [John R. Searle, Intrinsic Intentionality, Behavioral and Brain Sciences 3, 1980](../../sources/john-r-searle-intrinsic-intentionality-behavioral-and-brain-sciences-3-1980.json)
* [John R. Searle, Minds, Brains, and Programs, Behavioral and Brain Sciences 3, 1980](../../sources/john-r-searle-minds-brains-and-programs-behavioral-and-brain-sciences-3-1980.json)
* [Stevan Harnad, The Symbol Grounding Problem, 1990](../../sources/stevan-harnad-the-symbol-grounding-problem-1990.json)
* [Zenon Pylyshyn, The ‘Causal Power’ of Machines, 1980](../../sources/zenon-pylyshyn-the-causal-power-of-machines-1980.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
