# Tarski · The undefinability of truth

Why can a truth predicate succeed for every sentence of a lower language and fail for the language that contains it?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Undefinability/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Undefinability/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Undefinability/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Undefinability.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Truth applied to its own language](readings/original.json) | For at least one closed sentence of level n, the truth value of p on the sentence’s code differs from the truth value of the sentence itself. | [`undefinable`](results/original-undefinable.json) |
| [Truth for the preceding language](readings/contrast.json) | The new predicate is a legal one-input test at level n + 1. It judges every level n sentence correctly and gets at least one sentence of level n + 1 wrong. | [`hierarchy`](results/contrast-hierarchy.json) |

## Alternative assumptions

* [Can infinitely many uniform errors express different truth conditions?](readings/alternatives.json)
* [Can a lower truth predicate change its answers outside its language without disturbing a higher truth predicate?](readings/boundary.json)

## Related arguments

Why does the self-denying sentence become a true omission when proof replaces truth, and how far can consistency take that argument?

* [Liar · Rule out P(q) ↔ V(q) for all q.](readings/exchange-liar.json)
* [Test · Test what follows just from exact representation of acceptance.](readings/exchange-test.json)
* [Sound · Derive consistency and a true undecided sentence.](readings/exchange-sound.json)
* [One · Identify a true sentence missed by a test admitting only truths.](readings/exchange-one.json)
* [Lower · Can all lower truth equivalences coexist with substantive upper certification?](readings/exchange-lower.json)
* [Base · Can a consistent theory with these local consequences still decide D?](readings/exchange-base.json)
* [Checks · Does the internal rule taking theorems to claims of theoremhood force both exclusions?](readings/exchange-checks.json)
* [Return · Recover both exclusions and test internal reflection.](readings/exchange-return.json)

## Comparing interpretations

Can the indicated truth or falsity verdict be warranted for the sentence?

Yes requires a definite verdict of the stated kind by grounded evaluation, using strong Kleene clauses with open semantic values initially and previously assigned facts retained. No withholds the verdict. Include the explicit diagnostic about a total classical assignment separately. All extra remarks in the Nixon and Dean cases have definite ordinary values.

| Case | Claim to test | [Classical agreement](readings/comparison-classical-agreement.json) | [Strong Kleene](readings/comparison-strong-kleene.json) | [Supervaluation](readings/comparison-supervaluation.json) |
| --- | --- | --- | --- | --- |
| The indicated place names a different sentence whose ordinary content is known false. | Warrant the truth of the denial that the indicated sentence is true. | [yes](results/comparison-classical-agreement-classical-self.json) | [yes](results/comparison-strong-kleene-unset.json) | [yes](results/comparison-supervaluation-unset.json) |
| The indicated place names the very denial under evaluation. | Warrant its falsity. | [no](results/comparison-classical-agreement-classical-self.json) | [no](results/comparison-strong-kleene-unset.json) | [no](results/comparison-supervaluation-unset.json) |
| The same denial must receive a classical truth value agreeing with its semantic clause. | Conclude that neither total Boolean assignment satisfies the requirement. | [yes](results/comparison-classical-agreement-total.json) | [yes](results/comparison-strong-kleene-total.json) | [yes](results/comparison-supervaluation-total.json) |
| A statement simply affirms its own truth. | Warrant its truth. | [no](results/comparison-classical-agreement-classical-self.json) | [no](results/comparison-strong-kleene-unset.json) | [no](results/comparison-supervaluation-unset.json) |
| Dean and Nixon each say all the other’s statements are false, including these declarations. Dean has another true assertion. Every additional Nixon assertion is false. | Warrant Dean’s declaration as true. | [yes](results/comparison-classical-agreement-classical-pair.json) | [yes](results/comparison-strong-kleene-anchored.json) | [yes](results/comparison-supervaluation-anchored.json) |
| Reverse the independent evidence so Nixon has another true assertion and all additional Dean assertions are false. | Warrant Nixon’s declaration as true. | [yes](results/comparison-classical-agreement-classical-pair.json) | [yes](results/comparison-strong-kleene-anchored.json) | [yes](results/comparison-supervaluation-anchored.json) |
| Each has another true assertion. | Warrant both declarations as false. | [yes](results/comparison-classical-agreement-classical-pair.json) | [yes](results/comparison-strong-kleene-anchored.json) | [yes](results/comparison-supervaluation-anchored.json) |
| There are no further statements. | Warrant a definite value for Dean’s declaration. | [no](results/comparison-classical-agreement-classical-pair.json) | [no](results/comparison-strong-kleene-unset.json) | [no](results/comparison-supervaluation-unset.json) |
| A further report says that Dean’s declaration in bare is true or that it is not true. | Warrant this further report as true. | [yes](results/comparison-classical-agreement-classical-pair.json) | [no](results/comparison-strong-kleene-missing.json) | [yes](results/comparison-supervaluation-compound.json) |
| A separate report states that the self-denial in liar is true or that it is not true. | Warrant this separate report as true. | [no](results/comparison-classical-agreement-classical-self.json) | [no](results/comparison-strong-kleene-missing.json) | [yes](results/comparison-supervaluation-compound.json) |

## Revisiting the inference

**Common ground** — Retain the dependence of the text on the sentence it names and test a value for compatibility with the semantic clauses.

**Assumption under review** — Withdraw the exclusive focus on values reached from an initially empty partial assignment.

| Case | Claim to test | [Kleene stages](readings/revision-kleene-stages.json) | [Coupled completions](readings/revision-coupled-completions.json) | [Intrinsic fixed points](readings/revision-intrinsic-fixed-points.json) |
| --- | --- | --- | --- | --- |
| A sentence says of itself that it or its negation is true. Use strong Kleene fixed points. | Allow truth at an intrinsic fixed point. | [no](results/revision-kleene-stages-stages.json) | [yes](results/revision-coupled-completions-complete.json) | [yes](results/revision-intrinsic-fixed-points-positive.json) |
| A truth teller simply affirms its own truth. A second sentence is the disjunction of the truth teller with its negation. | Allow truth of this second sentence at an intrinsic strong Kleene fixed point. | [no](results/revision-kleene-stages-stages.json) | [yes](results/revision-coupled-completions-complete.json) | [no](results/revision-intrinsic-fixed-points-withheld.json) |

[Proposed reading](readings/reconsideration.json) — For intrinsic truth consider complete patterns of partial assignments and compare every common verdict.

The self-disjunction admits truth. Settling the separate report requires taking sides on the truth teller.

**Limit** — Only the four specified coordinates are tested. The coupled completion convention is substantive for two codes.

**Proofs** — [`returned`](results/reconsideration-returned.json)

## Sources

* [Alfred Tarski, The Concept of Truth in Formalized Languages, trans. J. H. Woodger](../../sources/alfred-tarski-the-concept-of-truth-in-formalized-languages-trans-j-h-woodger.json)
* [Alfred Tarski, The Semantic Conception of Truth and the Foundations of Semantics (1944)](../../sources/alfred-tarski-the-semantic-conception-of-truth-and-the-foundations-of-semantics-1944.json)
* [John Corcoran and Leonardo Weber, Tarski’s Convention T, Condition Beta (2015)](../../sources/john-corcoran-and-leonardo-weber-tarskis-convention-t-condition-beta-2015.json)
* [Kurt Gödel, Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I (1931)](../../sources/kurt-godel-uber-formal-unentscheidbare-satze-der-principia-mathematica-und.json)
* [Panu Raatikainen, Gödel’s Incompleteness Theorems, Stanford Encyclopedia of Philosophy](../../sources/panu-raatikainen-godels-incompleteness-theorems-stanford-encyclopedia-of-philosophy.json)
* [Saul Kripke, Outline of a Theory of Truth (1975)](../../sources/saul-kripke-outline-of-a-theory-of-truth-1975.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
