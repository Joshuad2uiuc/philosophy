# Russell · Self-membership

What changes if we start with a given set and keep just the members that omit themselves?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/SelfMembership/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/SelfMembership/Readings.lean) · [Comparison](../../../Philosophy/Arguments/SelfMembership/Comparison.lean) · [Revision](../../../Philosophy/Arguments/SelfMembership.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [One class containing all eligible objects](readings/original.json) | No object has as its members exactly those objects that are not members of themselves. | [`single_instance`](results/original-single-instance.json) |
| [Separate within an existing set](readings/contrast.json) | R belongs neither to itself nor to A. | [`outside`](results/contrast-outside.json) |

## Alternative assumptions

* [Does taking the power set after diagonal separation preserve all the original members?](readings/alternatives.json)
* [Can the same diagonal subset return after taking the power set twice?](readings/boundary.json)

## Related arguments

Can one keep a single extension for every concept by exempting the extension from its own membership test?

* [Old · No total e satisfies unrestricted agreement.](readings/exchange-old.json)
* [Except · Does Russell’s ordinary self-test still produce both implications for m?](readings/exchange-except.json)
* [Relocate · All objects equal e(∅).](readings/exchange-relocate.json)
* [Frege · For every f, m(x,e(f)) iff x differs from e(f) and f(x).](readings/exchange-frege.json)
* [Limited · Does revised agreement hold for this family?](readings/exchange-limited.json)
* [Raw · All objects equal e(∅).](readings/exchange-raw.json)

## Comparing interpretations

Does diagonal reversal rule out the proposed representation or association on the assumptions given?

Yes if the proposed rules together force the same test both ways at one eligible representative and thereby fail. No if these assumptions leave a coherent possibility. Do not infer the impossibility of a plurality from an impossible individual. In the network probes the range W collects those singular propositions which are products of some range that omits them. Admit W as a range, and give each admitted range a product in the domain of propositions unless specified otherwise.

| Case | Claim to test | [Direct self-application](readings/comparison-direct-self-application.json) | [Trace the full range](readings/comparison-trace-the-full-range.json) | [Trace membership at the product](readings/comparison-trace-membership-at-the-product.json) |
| --- | --- | --- | --- | --- |
| All objects including r are eligible. For each x, x belongs to r exactly when x does not belong to itself. | Rule out this r. | [yes](results/comparison-direct-self-application-direct.json) | [yes](results/comparison-trace-the-full-range-direct.json) | [yes](results/comparison-trace-membership-at-the-product-direct.json) |
| Only membership in r implying nonselfmembership is required, even at r. | Rule out this r. | [no](results/comparison-direct-self-application-witnesses.json) | [no](results/comparison-trace-the-full-range-witnesses.json) | [no](results/comparison-trace-membership-at-the-product-witnesses.json) |
| The many nonselfmembers are specified collectively by the condition on objects. No individual corresponding to them is required. | Rule out the collective specification. | [no](results/comparison-direct-self-application-witnesses.json) | [no](results/comparison-trace-the-full-range-witnesses.json) | [no](results/comparison-trace-membership-at-the-product-witnesses.json) |
| Require the biconditional at every object except r. The domain has at least one object other than r. | Rule out this restricted representative. | [no](results/comparison-direct-self-application-witnesses.json) | [no](results/comparison-trace-the-full-range-witnesses.json) | [no](results/comparison-trace-membership-at-the-product-witnesses.json) |
| A code r lies outside the initial subjects, but the rules separately extend the very same biconditional and significance to the code itself. | Rule out this code. | [yes](results/comparison-direct-self-application-outside-code.json) | [yes](results/comparison-trace-the-full-range-outside-code.json) | [yes](results/comparison-trace-membership-at-the-product-outside-code.json) |
| Different admitted ranges receive distinct propositions as products. | Rule out this system of products. | [no](results/comparison-direct-self-application-order.json) | [yes](results/comparison-trace-the-full-range-order.json) | [yes](results/comparison-trace-membership-at-the-product-order.json) |
| Products need preserve only joint truth. Different ranges may receive the same product. A true and a false proposition exist. | Rule out this system of products. | [no](results/comparison-direct-self-application-truth-only.json) | [no](results/comparison-trace-the-full-range-truth-only.json) | [no](results/comparison-trace-membership-at-the-product-truth-only.json) |
| Different ranges may share a product but must then agree on whether that product itself belongs to them. | Rule out this system of products. | [no](results/comparison-direct-self-application-order.json) | [no](results/comparison-trace-the-full-range-order.json) | [yes](results/comparison-trace-membership-at-the-product-order.json) |
| Every admitted range receives a distinct code in a separate domain. No code is itself a proposition or an eligible member of any range. | Rule out this coding. | [no](results/comparison-direct-self-application-separate.json) | [no](results/comparison-trace-the-full-range-separate.json) | [no](results/comparison-trace-membership-at-the-product-separate.json) |

## Revisiting the inference

**Common ground** — Keep an exact all-and-only requirement over eligible persons, including every active barber. Service means being shaved by at least one active barber.

**Assumption under review** — Withdraw the presumption that the entire range of a service must be represented by one person's acts.

| Case | Claim to test | [One representative of the whole range](readings/revision-one-representative-of-the-whole-range.json) | [Recover the individual entry](readings/revision-recover-the-individual-entry.json) | [One provider for each customer](readings/revision-one-provider-for-each-customer.json) |
| --- | --- | --- | --- | --- |
| One active barber in the population. The service must shave exactly those people who do not shave themselves. | Rule out this staffing arrangement as impossible. | [yes](results/revision-one-representative-of-the-whole-range-original.json) | [yes](results/revision-recover-the-individual-entry-singleton.json) | [yes](results/revision-one-provider-for-each-customer-exact-limit.json) |
| Two distinct active barbers in the population. Their combined service must shave exactly the nonselfshavers. Even require each customer to have a single provider. | Rule out this staffing arrangement as impossible. | [yes](results/revision-one-representative-of-the-whole-range-original.json) | [no](results/revision-recover-the-individual-entry-construct.json) | [no](results/revision-one-provider-for-each-customer-exact-limit.json) |

[Proposed reading](readings/reconsideration.json) — Transfer the contradiction at an eligible representative only when service of that person would give self-service. A unique provider per client does not supply this inference.

A sole barber is impossible. With two, each must serve the other. Unique service for each customer remains possible.

**Limit** — The team is a proposed variation on the barber story. The proof does not decide whether class self-membership is meaningful.

**Proofs** — [`point`](results/reconsideration-point.json) · [`original`](results/reconsideration-original.json)

## Sources

* [Bertrand Russell, The Philosophy of Logical Atomism, The Monist](../../sources/bertrand-russell-the-philosophy-of-logical-atomism-the-monist.json)
* [Bertrand Russell, The Principles of Mathematics, 1903](../../sources/bertrand-russell-the-principles-of-mathematics-1903.json)
* [Ernst Zermelo, Untersuchungen über die Grundlagen der Mengenlehre I, 1908](../../sources/ernst-zermelo-untersuchungen-uber-die-grundlagen-der-mengenlehre-i-1908.json)
* [Gottlob Frege, Grundgesetze der Arithmetik II, appendix, in Michael Beaney (ed.), The Frege Reader](../../sources/gottlob-frege-grundgesetze-der-arithmetik-ii-appendix-in-michael-beaney-ed-the-frege.json)
* [Jiří Raclavský, The Barber Paradox: On Its Paradoxicality and Its Relationship to Russell’s Paradox, 2014](../../sources/jiri-raclavsky-the-barber-paradox-on-its-paradoxicality-and-its-relationship-to.json)
* [Kevin Klement, Early Russell on Types and Plurals](../../sources/kevin-klement-early-russell-on-types-and-plurals.json)
* [Kevin Klement, Russell–Myhill Paradox, Internet Encyclopedia of Philosophy](../../sources/kevin-klement-russellmyhill-paradox-internet-encyclopedia-of-philosophy.json)
* [Scott Soames, The Rise of Analytic Philosophy](../../sources/scott-soames-the-rise-of-analytic-philosophy.json)
* [W. V. Quine, The Ways of Paradox](../../sources/w-v-quine-the-ways-of-paradox.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
