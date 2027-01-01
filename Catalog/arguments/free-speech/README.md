# Mill · The case for free speech

Does helping a listener get the answer right settle whether a speaker should be free to speak in a particular setting?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/FreeSpeech/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/FreeSpeech/Readings.lean) · [Comparison](../../../Philosophy/Arguments/FreeSpeech/Comparison.lean) · [Revision](../../../Philosophy/Arguments/FreeSpeech.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [What dissent reveals](readings/original.json) | A single rule defined on all evidence records can answer correctly in every situation if and only if, whenever two situations have the same initial information but different correct answers, at least one permitted speaker contributes something different. | [`discussion_iff`](results/original-discussion-iff.json) |
| [Speech as incitement](readings/contrast.json) | Allowing the speaker makes a correct answer possible in both situations. After the cost of the event, every answer rule earns less than silently guessing the first situation. | [`bystander_cost`](results/contrast-bystander-cost.json) |

## Alternative assumptions

* [Can a listener always reach a correct answer after finitely many adaptive questions if all reports together determine it?](readings/alternatives.json)
* [Can a bystander recover the critic’s share of the truth when the critic has permission to speak but goes unheard?](readings/boundary.json)

## Related arguments

Does an audience with one good defense of a true opinion need to hear criticism of its teacher?

* [Single · When can a listener recover a designated answer?](readings/exchange-single.json)
* [Multiple · When can a listener supply some adequate reply?](readings/exchange-multiple.json)
* [Delegate · Can a trained teacher supply a usable defense?](readings/exchange-delegate.json)
* [Public · Can the public tell whether the given reply succeeds?](readings/exchange-public.json)
* [Correct · Can a listener repair an exposed error?](readings/exchange-correct.json)

## Comparing interpretations

When can Mill's protection for a dissident opinion be withdrawn for this particular use?

Hold the informational contribution fixed. Assume the bystander can learn a missing truth and the opinion could be expressed independently in print. Yes on local probes means ordinary immunity against coercion can lapse. Yes on the note means retrospective punishment is eligible for consideration by the specified authority. No probe asserts a duty to punish. Assume no justification or defense beyond those specified.

| Case | Claim to test | [Instigation without further review](readings/comparison-instigation-without-further-review.json) | [Immediate danger with special review](readings/comparison-immediate-danger-with-special-review.json) | [Instigation with special review](readings/comparison-instigation-with-special-review.json) |
| --- | --- | --- | --- | --- |
| The charge of starvation is printed for general public discussion. Persuasion harms merchants' interests but creates no immediate danger. | The expression can lose ordinary immunity on these facts. | [no](results/comparison-instigation-without-further-review-local-rows.json) | [no](results/comparison-immediate-danger-with-special-review-local-rows.json) | [no](results/comparison-instigation-with-special-review-local-rows.json) |
| At a merchant's house the allegation is delivered orally to an excited crowd as an instigation to immediate violence. | This use can lose ordinary immunity despite its contribution to a bystander. | [yes](results/comparison-instigation-without-further-review-local-rows.json) | [yes](results/comparison-immediate-danger-with-special-review-local-rows.json) | [yes](results/comparison-instigation-with-special-review-local-rows.json) |
| Same crowd, danger and instigation. A printed placard conveys the charge. | This use can lose ordinary immunity. | [yes](results/comparison-instigation-without-further-review-local-rows.json) | [yes](results/comparison-immediate-danger-with-special-review-local-rows.json) | [yes](results/comparison-instigation-with-special-review-local-rows.json) |
| An accurate, dispassionate public report creates an immediate serious danger to the merchant from hostile listeners. The speech itself does not urge or instigate misconduct. | This use can lose ordinary immunity just for creating that danger. | [no](results/comparison-instigation-without-further-review-local-rows.json) | [yes](results/comparison-immediate-danger-with-special-review-local-rows.json) | [no](results/comparison-instigation-with-special-review-local-rows.json) |
| An author discusses the morality of tyrannicide as a general doctrine. No instigation to a specific act occurs. | The assailed government can consider punishing that advocacy on this ground alone. | [no](results/comparison-instigation-without-further-review-direct.json) | [no](results/comparison-immediate-danger-with-special-review-review.json) | [no](results/comparison-instigation-with-special-review-review.json) |
| A specific instigation creates immediate danger. No overt act follows. | The assailed government can consider retrospective punishment for instigation under the note. | [yes](results/comparison-instigation-without-further-review-overreach.json) | [no](results/comparison-immediate-danger-with-special-review-review.json) | [no](results/comparison-instigation-with-special-review-review.json) |
| After specific instigation and immediate danger an overt act follows. No probable connection is established. | The assailed government can consider punishment under this note. | [yes](results/comparison-instigation-without-further-review-overreach.json) | [no](results/comparison-immediate-danger-with-special-review-review.json) | [no](results/comparison-instigation-with-special-review-review.json) |
| After specific dangerous instigation an overt act follows with a probable connection. A foreign government would punish. | That government is eligible to punish under the note. | [yes](results/comparison-instigation-without-further-review-overreach.json) | [no](results/comparison-immediate-danger-with-special-review-review.json) | [no](results/comparison-instigation-with-special-review-review.json) |
| After specific dangerous instigation an overt act follows with a probable connection. The assailed government would act in self-defense. | That government can consider punishment under the note. | [yes](results/comparison-instigation-without-further-review-direct.json) | [yes](results/comparison-immediate-danger-with-special-review-review.json) | [yes](results/comparison-instigation-with-special-review-review.json) |

## Revisiting the inference

**Common ground** — What the audience can learn is distinct from what the speaker does by addressing someone.

**Assumption under review** — An urgent solicitation in a setting of serious possible loss always urges misconduct against someone else.

| Case | Claim to test | [Immediate danger](readings/revision-immediate-danger.json) | [Instigation](readings/revision-instigation.json) | [Compromised payment](readings/revision-compromised-payment.json) | [Designated use](readings/revision-designated-use.json) | [Danger to another](readings/revision-danger-to-another.json) |
| --- | --- | --- | --- | --- | --- | --- |
| A disinterested friend urges a competent, informed adult to gamble a large sum immediately. Only the gambler risks loss, using uncommitted funds. A bystander also learns a relevant fact. | The specific solicitation can lose ordinary immunity against interference on these facts. | [yes](results/revision-immediate-danger-same.json) | [yes](results/revision-instigation-same.json) | [no](results/revision-compromised-payment-contrast.json) | [no](results/revision-designated-use-specified.json) | [no](results/revision-danger-to-another-narrowed.json) |
| The same friend knowingly urges the same immediate bet, now with money entrusted for payment to another, without permission. Immediate serious loss is again likely. The bystander learns the same fact. | The specific solicitation can lose ordinary immunity against interference on these facts. | [yes](results/revision-immediate-danger-same.json) | [yes](results/revision-instigation-same.json) | [yes](results/revision-compromised-payment-contrast.json) | [yes](results/revision-designated-use-specified.json) | [yes](results/revision-danger-to-another-narrowed.json) |

[Proposed reading](readings/reconsideration.json) — Classify the obligation affected by the act urged before denying protection to disinterested counsel.

Ordinary private advice stays protected. Knowing solicitation of a diversion can lose immunity despite equal benefit to a listener.

**Limit** — The money model and application to advice are reconstructed. Commercial inducement and the ultimate intervention decision remain open.

**Proofs** — [`same`](results/reconsideration-same.json) · [`former`](results/reconsideration-former.json)

## Sources

* [Ava Thomas Wright, The Duty of Veracity, University of Georgia dissertation (2019)](../../sources/ava-thomas-wright-the-duty-of-veracity-university-of-georgia-dissertation-2019.json)
* [Christopher Macleod, Truth, Discussion, and Free Speech in On Liberty II](../../sources/christopher-macleod-truth-discussion-and-free-speech-in-on-liberty-ii.json)
* [Daniel Jacobson, A Defense of Mill’s Argument for the “Practical Inseparability” of the Liberties of Conscience (and the Absolutism It Entails)](../../sources/daniel-jacobson-a-defense-of-mills-argument-for-the-practical-inseparability-of-the.json)
* [David Brink, Mill’s Moral and Political Philosophy, Stanford Encyclopedia of Philosophy](../../sources/david-brink-mills-moral-and-political-philosophy-stanford-encyclopedia-of-philosophy.json)
* [John Stuart Mill, On Liberty (1859), Walter Scott edition](../../sources/john-stuart-mill-on-liberty-1859-walter-scott-edition.json)
* [Mehdi Shadmehr and Dan Bernhardt, State Censorship, manuscript](../../sources/mehdi-shadmehr-and-dan-bernhardt-state-censorship-manuscript.json)
* [Rae Langton, Speech Acts and Unspeakable Acts (1993)](../../sources/rae-langton-speech-acts-and-unspeakable-acts-1993.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
