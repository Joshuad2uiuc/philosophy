# Arrow · Social choice and impossibility

When a decisive voter is indifferent between two alternatives, may a second voter break the tie?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/SocialChoice/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/SocialChoice/Readings.lean) · [Comparison](../../../Philosophy/Arguments/SocialChoice/Comparison.lean) · [Revision](../../../Philosophy/Arguments/SocialChoice.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The full comparison](readings/original.json) | There is a voter whose strict preferences society always follows, for every pair of alternatives and every voting profile. | [`arrow`](results/original-arrow.json) |
| [Support in one direction](readings/contrast.json) | The rule respects unanimous strict preferences and lets the set strictly favoring one alternative over another determine whether society strictly favors it, for each ordered pair, if and only if it copies one voter’s entire ranking, ties included, on every profile. | [`TieBreaking.characterize_directed`](results/contrast-tiebreaking-characterize-directed.json) |

## Alternative assumptions

* [When two voters can tie, what forces society to consult the second voter on a first-voter tie and stop if both tie?](readings/alternatives.json)
* [If society ever chooses strictly while the primary voter is indifferent to everything, must a second voter have lasting power over ties?](readings/boundary.json)

## Related arguments

Can two voters each control a comparison with the same preferred alternative?

* [Rank · Any owner of a one-way guarantee is a strict dictator. Two owners must coincide.](readings/exchange-rank.json)
* [Chain · The three-option menu can lack a best item, so no rule works on every profile.](readings/exchange-chain.json)
* [Decide · Can both owners differ while every menu admits choice?](readings/exchange-decide.json)
* [Trans · Does even strict transitivity already exclude the two owners under independence?](readings/exchange-trans.json)
* [Finish · Can a complete social order at each profile retain all required strict edges?](readings/exchange-finish.json)
* [Defer · Can the second voter exercise power on primary ties under a complete transitive rule?](readings/exchange-defer.json)
* [Rest · Can two conditional guarantees coexist with unanimity of the two remaining voters?](readings/exchange-rest.json)

## Comparing interpretations

Does Arrow's strict dictator have to leave any actual decision to a second voter?

Two voters, three options, all weak orders, a complete transitive social order, strict unanimity and a designated strict dictator. Yes means a universal consequence over admissible rules for must claims or existence of a rule and witness for can claims. Compare versions of independence. Main targets take seriously Arrow's prose that delegates something when the first voter ties.

| Case | Claim to test | [Full pairwise independence](readings/comparison-full-pairwise-independence.json) | [Directed independence](readings/comparison-directed-independence.json) | [Some delegation](readings/comparison-some-delegation.json) |
| --- | --- | --- | --- | --- |
| The first voter ranks a above b. The second ranks b above a. | Every admissible rule puts a above b. | [yes](results/comparison-full-pairwise-independence-first-two.json) | [yes](results/comparison-directed-independence-first-two.json) | [yes](results/comparison-some-delegation-first-two.json) |
| Both voters preserve the full comparison of a and b but may move c. | The social comparison must be preserved. | [yes](results/comparison-full-pairwise-independence-first-two.json) | [yes](results/comparison-directed-independence-first-two.json) | [yes](results/comparison-some-delegation-first-two.json) |
| The first voter ties a pair and keeps the ballot fixed. | The second voter can reverse a strict social verdict on that pair by reversing their own strict preference. | [yes](results/comparison-full-pairwise-independence-partition.json) | [no](results/comparison-directed-independence-fixed-output.json) | [yes](results/comparison-some-delegation-partition.json) |
| Consider all primary ties on all pairs. | For every rule, there is at least one pair where the second voter can change the social comparison by changing their ballot alone on a primary tie. | [no](results/comparison-full-pairwise-independence-silent.json) | [no](results/comparison-directed-independence-fixed-output.json) | [yes](results/comparison-some-delegation-revision.json) |
| The primary voter is indifferent on a pair and the other has a strict preference. | Every admissible rule must follow that preference on every such pair. | [no](results/comparison-full-pairwise-independence-partition.json) | [no](results/comparison-directed-independence-fixed-output.json) | [no](results/comparison-some-delegation-partition.json) |
| The primary voter ties a and b and the other voter strictly favors a. Society ranks a above b. | That observation alone establishes that the second voter can change the social comparison of a and b by changing their own ballot. | [no](results/comparison-full-pairwise-independence-partition.json) | [invalid](results/comparison-directed-independence-fixed-output.json) | [no](results/comparison-some-delegation-partition.json) |
| Both voters are indifferent between every pair. | The social ranking must also be flat. | [no](results/comparison-full-pairwise-independence-partition.json) | [yes](results/comparison-directed-independence-fixed-output.json) | [no](results/comparison-some-delegation-partition.json) |

## Revisiting the inference

**Common ground** — With strict dictatorship and full independence, the social comparison on b and c during a primary tie depends only on the remaining comparison on b and c.

**Assumption under review** — Withdraw the assumption that a change somewhere on a primary tie suffices for the kind of influence required by the new binary procedure.

| Case | Claim to test | [Some delegation](readings/revision-some-delegation.json) | [Full pairwise independence](readings/revision-full-pairwise-independence.json) | [A binary decision on b and c](readings/revision-a-binary-decision-on-b-and-c.json) |
| --- | --- | --- | --- | --- |
| When the first voter ties, give a priority over b and c. Let the remaining ballot order b and c, including indifference. Consider that ballot moving from silence to favoring c. | The procedure meets May’s neutrality and positive responsiveness tests on the designated pair. | [yes](results/revision-some-delegation-inherited.json) | [yes](results/revision-full-pairwise-independence-inherited.json) | [yes](results/revision-a-binary-decision-on-b-and-c-tier.json) |
| Retain a’s priority. A remaining ballot indifferent on b and c still leaves them tied. Any strict opinion puts b above c. Consider again the change from silence to favoring c. | The procedure meets May’s neutrality and positive responsiveness tests on the designated pair. | [yes](results/revision-some-delegation-inherited.json) | [yes](results/revision-full-pairwise-independence-inherited.json) | [no](results/revision-a-binary-decision-on-b-and-c-voice.json) |

[Proposed reading](readings/reconsideration.json) — An effective second ballot suffices for some delegation. A promised one-voter majority on a designated tied pair also needs neutrality and positive responsiveness there.

Trigger gives the second voter power to change an outcome while failing both binary tests. Tiered implements the binary procedure without granting power over a.

**Limit** — The extra promise concerns a single pair with one remaining voter. May’s conditions impose no requirement on the rest of the procedure here.

**Proofs** — [`transfer`](results/reconsideration-transfer.json) · [`original`](results/reconsideration-original.json)

## Sources

* [Amartya Sen, The Impossibility of a Paretian Liberal, 1970](../../sources/amartya-sen-the-impossibility-of-a-paretian-liberal-1970-2.json)
* [Christian List, Social Choice Theory, Stanford Encyclopedia of Philosophy](../../sources/christian-list-social-choice-theory-stanford-encyclopedia-of-philosophy.json)
* [Elchanan Mossel and Omer Tamuz, Complete Characterization of Functions Satisfying the Conditions of Arrow’s Theorem, 2011](../../sources/elchanan-mossel-and-omer-tamuz-complete-characterization-of-functions-satisfying-the.json)
* [Kenneth J. Arrow, A Difficulty in the Concept of Social Welfare, 1950](../../sources/kenneth-j-arrow-a-difficulty-in-the-concept-of-social-welfare-1950.json)
* [Kenneth O. May, A Set of Independent Necessary and Sufficient Conditions for Simple Majority Decision, 1952](../../sources/kenneth-o-may-a-set-of-independent-necessary-and-sufficient-conditions-for-simple.json)
* [Michael Morreau, Arrow’s Theorem, Stanford Encyclopedia of Philosophy](../../sources/michael-morreau-arrows-theorem-stanford-encyclopedia-of-philosophy.json)
* [Tobias Nipkow, Social Choice Theory in HOL — Arrow and Gibbard-Satterthwaite, 2009](../../sources/tobias-nipkow-social-choice-theory-in-hol-arrow-and-gibbard-satterthwaite-2009.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
