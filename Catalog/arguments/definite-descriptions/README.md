# Russell · Definite descriptions

When France has no king, what does denying that its king is bald commit a speaker to?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/DefiniteDescriptions/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/DefiniteDescriptions/Readings.lean) · [Comparison](../../../Philosophy/Arguments/DefiniteDescriptions/Comparison.lean) · [Revision](../../../Philosophy/Arguments/DefiniteDescriptions.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Two scopes for denial](readings/original.json) | “It is false that the F is G” and “The F lacks G” have the same truth value if and only if exactly one object is F. | [`negation_scopes`](results/original-negation-scopes.json) |
| [A failed attempt to refer](readings/contrast.json) | The verdict is true exactly when there is a unique F and it is G, false exactly when there is a unique F and it lacks G, and undefined exactly when there is no unique F. | [`partial_read`](results/contrast-partial-read.json) |

## Alternative assumptions

* [Does agreement among all successful contextual restrictions settle a definite description?](readings/alternatives.json)
* [Can the predicate itself resolve an ambiguous description?](readings/boundary.json)

## Related arguments

Does a denial about the man meant amount to denying that the man who satisfies the description is happy?

* [Wide · Which verdicts survive empty reference?](readings/exchange-wide.json)
* [Drink · Can correcting the description and correcting the predicate concern different people?](readings/exchange-drink.json)
* [Local · Can restriction reproduce direct replies?](readings/exchange-local.json)
* [Shared · When does a single filter give all the right replies?](readings/exchange-shared.json)

## Comparing interpretations

When does a descriptive failure support a negative verdict about what is said?

Yes licenses the particular denial specified. For an ordinary rejection, require evidence against the predication surviving a coherent repair of uniqueness. Permit a negative belief supported initially only by nonexistence to survive when independently checkable in von Fintel’s sense. A no withholds the denial and need not imply assent. Keep the intended description fixed.

| Case | Claim to test | [Full denial](readings/comparison-full-denial.json) | [Refusal on failed reference](readings/comparison-refusal-on-failed-reference.json) | [Independent verification possible](readings/comparison-independent-verification-possible.json) | [Verification obtained](readings/comparison-verification-obtained.json) | [A specified register](readings/comparison-a-specified-register.json) |
| --- | --- | --- | --- | --- | --- | --- |
| One king, known to lack the property. | Reject the ordinary affirmative attribution. | [yes](results/comparison-full-denial-local-cases.json) | [yes](results/comparison-refusal-on-failed-reference-local-cases.json) | [yes](results/comparison-independent-verification-possible-local-cases.json) | [yes](results/comparison-verification-obtained-local-cases.json) | [yes](results/comparison-a-specified-register-replay.json) |
| One king, known to have the property. | Reject the ordinary affirmative attribution. | [no](results/comparison-full-denial-local-cases.json) | [no](results/comparison-refusal-on-failed-reference-local-cases.json) | [no](results/comparison-independent-verification-possible-local-cases.json) | [no](results/comparison-verification-obtained-local-cases.json) | [no](results/comparison-a-specified-register-replay.json) |
| No king. Nothing independently settles wisdom. Both wise and unwise are possible with uniqueness restored. | Reject the serious wisdom attribution as false. | [yes](results/comparison-full-denial-initial.json) | [no](results/comparison-refusal-on-failed-reference-initial.json) | [no](results/comparison-independent-verification-possible-revision.json) | [no](results/comparison-verification-obtained-revision.json) | [no](results/comparison-a-specified-register-replay.json) |
| Same absence and lack of evidence. | Explicitly deny the full proposition that exactly one king exists and is wise. | [yes](results/comparison-full-denial-local-cases.json) | [yes](results/comparison-refusal-on-failed-reference-local-cases.json) | [yes](results/comparison-independent-verification-possible-local-cases.json) | [yes](results/comparison-verification-obtained-local-cases.json) | [yes](results/comparison-a-specified-register-replay.json) |
| Same absence and lack of evidence. | Affirm that exactly one king exists and is unwise. | [no](results/comparison-full-denial-local-cases.json) | [no](results/comparison-refusal-on-failed-reference-local-cases.json) | [no](results/comparison-independent-verification-possible-local-cases.json) | [no](results/comparison-verification-obtained-local-cases.json) | [no](results/comparison-a-specified-register-replay.json) |
| Two kings, only one wise. No contextual selection. | Explicitly deny the full proposition that exactly one king exists and is wise. | [yes](results/comparison-full-denial-local-cases.json) | [yes](results/comparison-refusal-on-failed-reference-local-cases.json) | [yes](results/comparison-independent-verification-possible-local-cases.json) | [yes](results/comparison-verification-obtained-local-cases.json) | [yes](results/comparison-a-specified-register-replay.json) |
| No king. The exhibition was closed to all visitors. Independent attendance records already establish this. The exhibition is the topic. | Reject the claim that the exhibition received a visit by the king. | [yes](results/comparison-full-denial-initial.json) | [no](results/comparison-refusal-on-failed-reference-initial.json) | [yes](results/comparison-independent-verification-possible-revision.json) | [yes](results/comparison-verification-obtained-revision.json) | [yes](results/comparison-a-specified-register-replay.json) |
| No king. The participants believe no French monarch visits Australia this week solely because France has no king. A salient independent Australian register could establish their no-visit belief without settling whether France has a king. It has not been consulted. | Reject the positive state-visit claim. | [yes](results/comparison-full-denial-initial.json) | [no](results/comparison-refusal-on-failed-reference-initial.json) | [yes](results/comparison-independent-verification-possible-revision.json) | [no](results/comparison-verification-obtained-revision.json) | [yes](results/comparison-a-specified-register-replay.json) |
| The same no-visit belief rests on nonexistence. The only salient record merely repeats the fact that the throne is vacant. Granting uniqueness leaves both visit outcomes live. | Reject the positive state-visit claim. | [yes](results/comparison-full-denial-initial.json) | [no](results/comparison-refusal-on-failed-reference-initial.json) | [no](results/comparison-independent-verification-possible-revision.json) | [no](results/comparison-verification-obtained-revision.json) | [no](results/comparison-a-specified-register-replay.json) |

## Revisiting the inference

**Common ground** — An ordinary rejection after reference failure requires an admissible repair restoring uniqueness and exclusion of the predicate throughout the surviving repairs.

**Assumption under review** — Remove the local assumption of a separate register or inquiry into the specified individual's property. Background constraints on possible ownership may have an independent basis.

| Case | Claim to test | [Possible verification](readings/revision-possible-verification.json) | [Inspection](readings/revision-inspection.json) | [Record alone](readings/revision-record-alone.json) | [Retained law](readings/revision-retained-law.json) |
| --- | --- | --- | --- | --- | --- |
| France has no king. No personal record is available. The parties accept independently that no unicorns exist. Require every owned animal to exist. Either potential king could reign. | Reject the ordinary affirmative that the king of France owns a unicorn. | [yes](results/revision-possible-verification-retained.json) | [no](results/revision-inspection-retained.json) | [no](results/revision-record-alone-register.json) | [yes](results/revision-retained-law-pressure.json) |
| Same vacancy, no personal record and same ownership constraint. Horses exist. No individual holdings are settled. The only basis for excluding a royal horse owner is the vacancy. | Reject the ordinary affirmative that the king of France owns a horse. | [no](results/revision-possible-verification-retained.json) | [no](results/revision-inspection-retained.json) | [no](results/revision-record-alone-register.json) | [no](results/revision-retained-law-pressure.json) |

[Proposed reading](readings/reconsideration.json) — Retain the coherent exclusion rule and admit an independently grounded restriction on what can be owned.

An empty animal inventory excludes ownership without excluding a king. Excluding all kings would defeat the repair itself.

**Limit** — Whether a belief has an independent basis is supplied. The construction does not determine speakers’ judgments.

**Proofs** — [`old`](results/reconsideration-old.json)

## Sources

* [Bertrand Russell, On Denoting (1905)](../../sources/bertrand-russell-on-denoting-1905.json)
* [Kai von Fintel, The King of France, manuscript (June 2001)](../../sources/kai-von-fintel-the-king-of-france-manuscript-june-2001.json)
* [Kai von Fintel, Would You Believe It? The King of France Is Back! (2004)](../../sources/kai-von-fintel-would-you-believe-it-the-king-of-france-is-back-2004.json)
* [Keith Donnellan, Reference and Definite Descriptions (1966)](../../sources/keith-donnellan-reference-and-definite-descriptions-1966.json)
* [Márta Abrusán and Kriszta Szendrői, Experimenting with the King of France](../../sources/marta-abrusan-and-kriszta-szendroi-experimenting-with-the-king-of-france.json)
* [P. F. Strawson, On Referring (1950)](../../sources/p-f-strawson-on-referring-1950.json)
* [Saul Kripke, Speaker’s Reference and Semantic Reference](../../sources/saul-kripke-speakers-reference-and-semantic-reference.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
