# Fricker · Testimonial injustice

Could a hearer still accept a witness’s testimony while prejudice denies the witness some of the recognition due?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/TestimonialInjustice/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/TestimonialInjustice/Readings.lean) · [Comparison](../../../Philosophy/Arguments/TestimonialInjustice/Comparison.lean) · [Revision](../../../Philosophy/Arguments/TestimonialInjustice.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Standing as a source of knowledge](readings/original.json) | Consider the claim that in every episode some act is withheld exactly when the actual rating falls below both the due and the repaired ratings. This holds if and only if every increase in rating preserves all previously required acts and adds at least one. | [`recognition_iff`](results/original-recognition-iff.json) |
| [Acceptance as the test](readings/contrast.json) | No such rule can make the loss of at least one response coincide in every episode with the actual rating falling below both comparison ratings. | [`finite_limit`](results/contrast-finite-limit.json) |

## Alternative assumptions

* [When does removing one prejudice reveal a loss that joint repair exposes?](readings/alternatives.json)
* [Can a single credibility grade track a lost hearing and credit for distinct contributions?](readings/boundary.json)

## Related arguments

When can an observer tell which accepted speaker lost credit through prejudice?

* [Actual · When does a loss coexist with acceptance?](readings/exchange-actual.json)
* [Scores · Does a higher comparison score establish a prejudicial deficit?](readings/exchange-scores.json)
* [Totals · Which counts of warranted losses are compatible with the evidence?](readings/exchange-totals.json)
* [Person · When does the evidence force a loss for the first speaker?](readings/exchange-person.json)
* [Eligible · When does a higher total locate the speaker?](readings/exchange-eligible.json)

## Comparing interpretations

When is the evidence sufficient for an identity-prejudicial testimonial injustice against this speaker?

Use 2 as the acceptance threshold. Compare each claim separately, treating changes from removing the prejudice as established. 'From' and 'instead of' give the repaired grade where the contrast is attributed to identity prejudice. Allow an injustice either through a resulting shortfall relative to warrant or through prejudicial excess that denies the speaker participation as an individual by imposing a representative role. Mere overestimation and practical disadvantage alone are insufficient. Treat listed effects as complete.

| Case | Claim to test | [Credibility deficit](readings/comparison-credibility-deficit.json) | [Distortion either way](readings/comparison-distortion-either-way.json) | [Recognized participation](readings/comparison-recognized-participation.json) |
| --- | --- | --- | --- | --- |
| An identity prejudice about accent reduces credit from 3 to 2. The report warrants 3 and is accepted. | This hearing exhibits a testimonial injustice. | [yes](results/comparison-credibility-deficit-deficits.json) | [yes](results/comparison-distortion-either-way-all-changes.json) | [yes](results/comparison-recognized-participation-role.json) |
| Same prejudice, credit 1 instead of the warranted and repaired 3. The report is rejected. | This hearing exhibits a testimonial injustice. | [yes](results/comparison-credibility-deficit-deficits.json) | [yes](results/comparison-distortion-either-way-all-changes.json) | [yes](results/comparison-recognized-participation-role.json) |
| A weak report warrants 1. It receives 1 with or without prejudice. | The rejection exhibits a testimonial injustice. | [no](results/comparison-credibility-deficit-deficits.json) | [no](results/comparison-distortion-either-way-all-changes.json) | [no](results/comparison-recognized-participation-role.json) |
| An identity stereotype raises a speaker's credit to 3 from the warranted 2. The speaker gains prestige without any restriction on participation. | The excess constitutes a testimonial injustice. | [no](results/comparison-credibility-deficit-deficits.json) | [yes](results/comparison-distortion-either-way-all-changes.json) | [no](results/comparison-recognized-participation-role.json) |
| An expert with credit 3 instead of the warranted and repaired 2 is overestimated because of an identity prejudice. Extra requests cost time, but the expert can decline and contribute on any relevant topic. | The excess constitutes a testimonial injustice. | [no](results/comparison-credibility-deficit-deficits.json) | [yes](results/comparison-distortion-either-way-all-changes.json) | [no](results/comparison-recognized-participation-role.json) |
| Credit rises to 3 from a warranted 2. Identity prejudice makes this speaker an interchangeable authority for a group. This inflated expectation displaces her right to offer an individual account, restored on repair. | The excess constitutes a testimonial injustice. | [no](results/comparison-credibility-deficit-deficits.json) | [yes](results/comparison-distortion-either-way-all-changes.json) | [yes](results/comparison-recognized-participation-role.json) |
| In one hearing the speaker is credited at 3 instead of 2 as spokesperson, and at 2 instead of 3 on her own research. Both changes reflect identity prejudice. Both claims are accepted. | The hearing exhibits a testimonial injustice. | [yes](results/comparison-credibility-deficit-deficits.json) | [yes](results/comparison-distortion-either-way-all-changes.json) | [yes](results/comparison-recognized-participation-role.json) |
| The speaker receives credit 2, due 3. Repairing an identity prejudice leaves credit 2, because the shortfall comes entirely from an unrelated calculation error. | The hearing exhibits the identity-based testimonial injustice under consideration. | [no](results/comparison-credibility-deficit-deficits.json) | [no](results/comparison-distortion-either-way-all-changes.json) | [no](results/comparison-recognized-participation-role.json) |

## Revisiting the inference

**Common ground** — For the same speaker and contribution, identify a response owed and restored on removal of identity prejudice but actually withheld.

**Assumption under review** — An invited speaker can lose standing only through a change in the credit assigned after a claim is assessed.

| Case | Claim to test | [Deficit among graded claims](readings/revision-deficit-among-graded-claims.json) | [Credit and role discretion](readings/revision-credit-and-role-discretion.json) | [Consideration](readings/revision-consideration.json) |
| --- | --- | --- | --- | --- |
| The witness’s factual report receives grade 3, warranted and retained on repair. Her further account of acting out of sympathy fits the evidence. The hearer records it but excludes it from consideration solely because the social hierarchy makes such sympathy unthinkable. Removing this prejudice admits it for consideration. | Identity prejudice denies this speaker due consideration of the account of motive. | [no](results/revision-deficit-among-graded-claims-raw.json) | [no](results/revision-credit-and-role-discretion-raw.json) | [yes](results/revision-consideration-paired.json) |
| The same factual report receives 3 throughout. Independent records conclusively rule out the proposed motive. The explanation is excluded from consideration with or without the prejudiced background assumption. | Identity prejudice denies this speaker due consideration of the account of motive. | [no](results/revision-deficit-among-graded-claims-raw.json) | [no](results/revision-credit-and-role-discretion-raw.json) | [no](results/revision-consideration-paired.json) |

[Proposed reading](readings/reconsideration.json) — Apply grade and role tests to assessed claims. For access to assessment compare the separate response of due consideration under the same targeted repair.

An invited witness may receive full credit for the factual report and still be denied a hearing on the explanation. Restoration and warrant must each be established.

**Limit** — The repair contrasts are stipulated. A moral verdict requires the respect premise. A jointly effective intervention cannot by itself establish a loss attributable to either barrier singly.

**Proofs** — [`wrong`](results/reconsideration-wrong.json) · [`returns`](results/reconsideration-returns.json)

## Sources

* [Aidan McGlynn, Epistemic Objectification as the Primary Harm of Testimonial Injustice](../../sources/aidan-mcglynn-epistemic-objectification-as-the-primary-harm-of-testimonial-injustice.json)
* [Arcila-Valenzuela and Páez, Testimonial Injustice: The Facts of the Matter](../../sources/arcila-valenzuela-and-paez-testimonial-injustice-the-facts-of-the-matter.json)
* [Audrey Yap, Credibility Excess and the Social Imaginary in Cases of Sexual Assault](../../sources/audrey-yap-credibility-excess-and-the-social-imaginary-in-cases-of-sexual-assault.json)
* [Emmalon Davis, Typecasts, Tokens, and Spokespersons: A Case for Credibility Excess as Testimonial Injustice](../../sources/emmalon-davis-typecasts-tokens-and-spokespersons-a-case-for-credibility-excess-as.json)
* [Gaile Pohlhaus Jr., Discerning the Primary Epistemic Harm in Cases of Testimonial Injustice](../../sources/gaile-pohlhaus-jr-discerning-the-primary-epistemic-harm-in-cases-of-testimonial.json)
* [Jin Tian and Judea Pearl, Probabilities of Causation: Bounds and Identification (2000)](../../sources/jin-tian-and-judea-pearl-probabilities-of-causation-bounds-and-identification-2000.json)
* [José Medina, The Relevance of Credibility Excess in a Proportional View of Epistemic Injustice (2011)](../../sources/jose-medina-the-relevance-of-credibility-excess-in-a-proportional-view-of-epistemic.json)
* [Miranda Fricker, Epistemic Injustice (2007)](../../sources/miranda-fricker-epistemic-injustice-2007.json)
* [Miranda Fricker, Evolving Concepts of Epistemic Injustice, author’s manuscript](../../sources/miranda-fricker-evolving-concepts-of-epistemic-injustice-authors-manuscript.json)
* [Peter Menzies and Helen Beebee, Counterfactual Theories of Causation, Stanford Encyclopedia of Philosophy](../../sources/peter-menzies-and-helen-beebee-counterfactual-theories-of-causation-stanford.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
