# Zhuangzi and Huizi · The happiness of fish

Can Huizi know that Zhuangzi lacks knowledge of the fish’s joy while conceding that he does not know Zhuangzi?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/HappinessOfFish/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/HappinessOfFish/Readings.lean) · [Comparison](../../../Philosophy/Arguments/HappinessOfFish/Comparison.lean) · [Revision](../../../Philosophy/Arguments/HappinessOfFish.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A claim about another’s ignorance](readings/original.json) | Huizi knows that Zhuangzi does not know the claim if and only if, for every scene v matching Huizi’s current signal, there is a scene where the claim is false and Zhuangzi gets the same signal as in v. | [`knows_ignorance_iff`](results/original-knows-ignorance-iff.json) |
| [Returning to a shared sight](readings/contrast.json) | In the calm scene with easy swimming and actual enjoyment, Huizi cannot settle every question about Zhuangzi’s knowledge. He does know that Zhuangzi lacks knowledge of actual enjoyment. The fish enjoy themselves and Zhuangzi knows the outward sign is present. | [`specific_without_total`](results/contrast-specific-without-total.json) |

## Alternative assumptions

* [Can Huizi know Zhuangzi’s ignorance in turbulent water if calm swimming reliably indicates joy?](readings/alternatives.json)
* [Can both questions on the bridge grant knowledge while keeping their parallel form?](readings/boundary.json)

## Related arguments

What must the resemblance between Huizi and Zhuangzi, and Zhuangzi and the fish, preserve to let Huizi know that Zhuangzi fails to know their joy?

* [Concession · If Huizi cannot settle whether Zhuangzi knows, does the retort defeat Huizi’s assertion even when its content is true?](readings/exchange-concession.json)
* [Structure · Can Huizi transfer his incomplete access to Zhuangzi into ignorance of joy?](readings/exchange-structure.json)
* [Particular · Which matched differences entail ¬K z p at w?](readings/exchange-particular.json)
* [Everywhere · Which matched differences entail K h (¬K z p) at w?](readings/exchange-everywhere.json)
* [Classify · Could a rule about which differences matter license Huizi’s inference from incomplete access to warranted denial?](readings/exchange-classify.json)
* [Display · Does a visible display carry recognition of ease through to recognition of felt joy?](readings/exchange-display.json)
* [Coherent · Can Huizi give a single matching across his range and consistently concede incomplete access?](readings/exchange-coherent.json)

## Comparing interpretations

What can the observer know of these fish given accessible evidence of ease in their environment?

Yes requires truth throughout the relevant alternatives. Use a shared human standard for calling the leisurely activity of these fish happy. Distinguish a claim about an actual feeling and a general principle across habitats. A no withholds the inference, including when its conclusion happens to be true.

| Case | Claim to test | [Human application](readings/comparison-human-application.json) | [Secure activity](readings/comparison-secure-activity.json) | [This comparison](readings/comparison-this-comparison.json) |
| --- | --- | --- | --- | --- |
| The two people know the fish are swimming leisurely. Their human standard counts this as happy activity. | Zhuangzi knows that the scene qualifies under this standard. | [yes](results/comparison-human-application-instance-test.json) | [yes](results/comparison-secure-activity-instance-test.json) | [yes](results/comparison-this-comparison-instance-test.json) |
| They are on the bridge but the surface hides whether the fish are swimming leisurely. Their standard here tests just such activity. | Location alone establishes that the scene qualifies. | [no](results/comparison-human-application-controls.json) | [no](results/comparison-secure-activity-controls.json) | [no](results/comparison-this-comparison-controls.json) |
| Huizi knows Zhuangzi is no fish, and is himself distinct from Zhuangzi. | Reject the rule that no one can know any fact about a distinct being. | [yes](results/comparison-human-application-species.json) | [yes](results/comparison-secure-activity-species.json) | [yes](results/comparison-this-comparison-species.json) |
| Huizi’s knowledge of species difference alone is given. No information on the activity of these fish is supplied. | Zhuangzi thereby knows that these fish feel joy. | [no](results/comparison-human-application-controls.json) | [no](results/comparison-secure-activity-controls.json) | [no](results/comparison-this-comparison-controls.json) |
| The observers know the fish swim at ease and play. Whether the setting is secure for these fish is left unspecified. | They know the fish feel joy. | [no](results/comparison-human-application-controls.json) | [no](results/comparison-secure-activity-controls.json) | [no](results/comparison-this-comparison-controls.json) |
| They know these fish are at ease in a secure native setting and recognize joy in their own secure rambling on land. | Zhuangzi knows these fish really feel joy. | [no](results/comparison-human-application-rival.json) | [yes](results/comparison-secure-activity-rival.json) | [yes](results/comparison-this-comparison-deictic.json) |
| Same evidence as home. | Zhuangzi knows that every fish observed at ease in a secure native setting enjoys it. | [no](results/comparison-human-application-rival.json) | [yes](results/comparison-secure-activity-rival.json) | [no](results/comparison-this-comparison-deictic.json) |
| As in home, but explicitly grant the known general connection of such secure activity to enjoyment in fish. | Zhuangzi knows these fish feel joy. | [yes](results/comparison-human-application-instance-test.json) | [yes](results/comparison-secure-activity-instance-test.json) | [yes](results/comparison-this-comparison-instance-test.json) |
| As in home, both know it is shared evidence and that both can apply the human standard. | Huizi knows that Zhuangzi can correctly identify these fish as happy by that human standard. | [yes](results/comparison-human-application-instance-test.json) | [yes](results/comparison-secure-activity-instance-test.json) | [yes](results/comparison-this-comparison-instance-test.json) |

## Revisiting the inference

**Common ground** — Credit a public judgment of ease in an appropriate context. Keep felt joy and the general rule distinct.

**Assumption under review** — Withdraw the assumption that an easy-looking motion always displays free activity by these fish.

| Case | Claim to test | [Public movement](readings/revision-public-movement.json) | [Secure activity](readings/revision-secure-activity.json) | [Test the fish’s response](readings/revision-test-the-fishs-response.json) |
| --- | --- | --- | --- | --- |
| A smooth dive in safe water accompanies music that people enjoy. A further check shows voluntary return to the source and continued free play, independently distinguishing such play from withdrawal. | Apply the judgment of happy activity to these fish. | [yes](results/revision-public-movement-motion.json) | [no](results/revision-secure-activity-guarded.json) | [yes](results/revision-test-the-fishs-response-probes.json) |
| The same smooth dive in safe water. People seek out the music, but this motion alone could equally be withdrawal. No further check on the fish is available. | Apply the judgment of happy activity to these fish. | [yes](results/revision-public-movement-motion.json) | [no](results/revision-secure-activity-guarded.json) | [no](results/revision-test-the-fishs-response-probes.json) |

[Proposed reading](readings/reconsideration.json) — Use a sign of ease only where the available checks exclude withdrawal in the relevant alternatives.

Even a reliable law about ease cannot identify an ambiguous dive. The [two checks together](../../../Philosophy/Arguments/HappinessOfFish.lean#L60) identify play in the proposed model. An observer who [also knows the law](../../../Philosophy/Arguments/HappinessOfFish.lean#L89-L92) can then infer joy.

**Limit** — In `actual`, play fixes both ease and felt joy by definition. The proof of `returned` therefore gives no independent reason to infer joy from ease. The [pool comparison](../../../Docs/Premises.md#the-happiness-of-fish) lets joy vary while play stays fixed. Other motives can still invalidate the checks.

**Proofs** — [`returned`](results/reconsideration-returned.json)

## Sources

* [Guo Xiang, commentary on Zhuangzi](../../sources/guo-xiang-commentary-on-zhuangzi.json)
* [Jenelle Gloria Salisbury, The Unity of Consciousness and the First-Person Perspective](../../sources/jenelle-gloria-salisbury-the-unity-of-consciousness-and-the-first-person-perspective.json)
* [Lea Cantor, Zhuangzi on ‘happy fish’ and the limits of human knowledge](../../sources/lea-cantor-zhuangzi-on-happy-fish-and-the-limits-of-human-knowledge.json)
* [Michael Beaney, Swimming Happily in Chinese Logic](../../sources/michael-beaney-swimming-happily-in-chinese-logic.json)
* [Norman Y. Teng, The Relatively Happy Fish Revisited, author’s manuscript](../../sources/norman-y-teng-the-relatively-happy-fish-revisited-authors-manuscript.json)
* [Richard John Lynn, Birds and Beasts in the Zhuangzi (2019)](../../sources/richard-john-lynn-birds-and-beasts-in-the-zhuangzi-2019.json)
* [S. Evan Kreider, Epistemology and Ethics in Zhuangzi](../../sources/s-evan-kreider-epistemology-and-ethics-in-zhuangzi.json)
* [Zhuangzi, Autumn Floods, bilingual edition and trans. David K. Jordan](../../sources/zhuangzi-autumn-floods-bilingual-edition-and-trans-david-k-jordan.json)
* [Zhuangzi, Chinese Text Project](../../sources/zhuangzi-chinese-text-project.json)
* [Zhuangzi, in The Texts of Taoism, vol. II, trans. James Legge](../../sources/zhuangzi-in-the-texts-of-taoism-vol-ii-trans-james-legge.json)
* [Zhuangzi, 南華真經, Shidian Guji](../../sources/zhuangzi-shidian-guji.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
