# Sen · The impossibility of a Paretian liberal

Can a rule respect unanimity if two people can each settle a comparison in just one direction?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/ParetianLiberal/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/ParetianLiberal/Readings.lean) · [Comparison](../../../Philosophy/Arguments/ParetianLiberal/Comparison.lean) · [Revision](../../../Philosophy/Arguments/ParetianLiberal.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Authority in either direction](readings/original.json) | For some admissible profile, there is a nonempty finite menu with no unbeaten option. | [`liberal_paradox`](results/original-liberal-paradox.json) |
| [Authority in one direction](readings/contrast.json) | Such a rule exists exactly when the powers have the same winner (a equals c) or the same loser (b equals d). | [`one_way_iff`](results/contrast-one-way-iff.json) |

## Alternative assumptions

* [Does private control of an action entail authority over the resulting social comparison?](readings/alternatives.json)
* [Can both readers hold their individual powers yet reach an outcome both rank below another available one?](readings/boundary.json)

## Related arguments

Can protecting personal comparisons coexist with unanimity once the readers take account of one another’s choices?

* [Start · Does the union of required comparisons always have an undefeated choice?](readings/exchange-start.json)
* [Intensity · What restriction on one order could prevent a cycle?](readings/exchange-intensity.json)
* [Domain · Does a single restrained reader protect menu choice against every ranking of the other?](readings/exchange-domain.json)
* [Priority · When do the priority comparisons permit a choice?](readings/exchange-priority.json)
* [Limited · Do both powers survive, and which unanimous comparison must go?](readings/exchange-limited.json)
* [Four · Does the priority rule also work on fixed disjoint pairs?](readings/exchange-four.json)

## Comparing interpretations

Which rankings can close the cycle, and what would settle this particular book case?

Write X for the first reader reading, Y for the second, Z for neither. Orders run best to worst. The original orders ZXY and XYZ give the two personal comparisons Z above X and Y above Z. Keep these rights in force. Apply strict unanimity to the orders actually endorsed after reflection, retaining an unchanged order when no revision was adopted. Compatibility means a social ranking honors both rules with an unbeaten option on every nonempty menu.

| Case | Claim to test | [Initial satisfactions](readings/comparison-initial-satisfactions.json) | [Preferred ranking](readings/comparison-preferred-ranking.json) | [Adopted ranking](readings/comparison-adopted-ranking.json) |
| --- | --- | --- | --- | --- |
| The original orders ZXY and XYZ stand unchanged. | Rights and strict unanimity force a cycle. | [yes](results/comparison-initial-satisfactions-replay.json) | [yes](results/comparison-preferred-ranking-replay.json) | [yes](results/comparison-adopted-ranking-replay.json) |
| The second reader rates the alternative YZX morally higher but retains XYZ. The first reader keeps ZXY. | The expressed approval of a revision suffices for compatibility. | [no](results/comparison-initial-satisfactions-replay.json) | [yes](results/comparison-preferred-ranking-replay.json) | [no](results/comparison-adopted-ranking-replay.json) |
| Only the second reader adopts YZX in place of XYZ. The first reader keeps ZXY. | Rights and strict unanimity are compatible for this profile. | [no](results/comparison-initial-satisfactions-replay.json) | [yes](results/comparison-preferred-ranking-replay.json) | [yes](results/comparison-adopted-ranking-replay.json) |
| The same single adoption. The initial satisfactions remain unchanged. | Strict unanimity still requires society to place X above Y. | [yes](results/comparison-initial-satisfactions-replay.json) | [no](results/comparison-preferred-ranking-replay.json) | [no](results/comparison-adopted-ranking-replay.json) |
| Starting at ZXY and YZX, the second reader adopts XYZ. The first reader keeps ZXY. | Rights and strict unanimity force a cycle. | [no](results/comparison-initial-satisfactions-replay.json) | [yes](results/comparison-preferred-ranking-replay.json) | [yes](results/comparison-adopted-ranking-replay.json) |
| From the original orders both readers adopt YZX. | Strict unanimity itself requires Y above X. | [no](results/comparison-initial-satisfactions-replay.json) | [yes](results/comparison-preferred-ranking-replay.json) | [yes](results/comparison-adopted-ranking-replay.json) |
| Only the second reader adopts YZX from the original profile. | Both readers now agree on both protected pairs. | [no](results/comparison-initial-satisfactions-replay.json) | [no](results/comparison-preferred-ranking-replay.json) | [no](results/comparison-adopted-ranking-replay.json) |
| The original profile is permitted. The second reader is encouraged to adopt YZX and may decline. | The policy guarantees compatibility across all possible outcomes of that discussion. | [no](results/comparison-initial-satisfactions-replay.json) | [yes](results/comparison-preferred-ranking-replay.json) | [no](results/comparison-adopted-ranking-replay.json) |
| The initial orders are both YZX and neither changes. | Both rules admit a ranking with Y unbeaten on the full menu. | [yes](results/comparison-initial-satisfactions-clear.json) | [yes](results/comparison-preferred-ranking-clear.json) | [yes](results/comparison-adopted-ranking-clear.json) |

## Revisiting the inference

**Common ground** — Respect unanimous comparisons and exclude an outcome when the authorized party strictly prefers its protected alternative on the menu.

**Assumption under review** — One individual controls each protected comparison in both directions.

| Case | Claim to test | [Preferred ranking](readings/revision-preferred-ranking.json) | [Adopted ranking](readings/revision-adopted-ranking.json) | [Joint assent](readings/revision-joint-assent.json) |
| --- | --- | --- | --- | --- |
| Edwin ranks ZXY and the judge XYZ from best to worst. Angelina ranks XYZ. All judgments stand. Either spouse can veto that match and a willing couple can favor it over Z. | The required comparisons leave no unbeaten choice on the full menu. | [yes](results/revision-preferred-ranking-inherited.json) | [yes](results/revision-adopted-ranking-inherited.json) | [yes](results/revision-joint-assent-split.json) |
| Keep both men’s unchanged orders. Angelina ranks XZY throughout. The same one-sided rights apply. All still prefer X to Y. | The required comparisons leave no unbeaten choice on the full menu. | [yes](results/revision-preferred-ranking-inherited.json) | [yes](results/revision-adopted-ranking-inherited.json) | [no](results/revision-joint-assent-split.json) |

[Proposed reading](readings/reconsideration.json) — Assign rights direction by direction. Either participant may veto the match against no match.

Changing Angelina’s veto can remove a cycle despite the same unanimous comparison and the same two men’s orders.

**Limit** — The veto compares options available together. It is inadequate as an absolute ban on a match when no refusal option exists.

**Proofs** — [`men_same`](results/reconsideration-men-same.json) · [`returned`](results/reconsideration-returned.json)

## Sources

* [Amartya Sen, Rights: Formulation and Consequences](../../sources/amartya-sen-rights-formulation-and-consequences.json)
* [Amartya Sen, The Impossibility of a Paretian Liberal (1970)](../../sources/amartya-sen-the-impossibility-of-a-paretian-liberal-1970.json)
* [Christian List, Republican Freedom and the Rule of Law, revised December 2005](../../sources/christian-list-republican-freedom-and-the-rule-of-law-revised-december-2005.json)
* [Christian List, Social Choice Theory](../../sources/christian-list-social-choice-theory.json)
* [Christian List, The Impossibility of a Paretian Republican?, revised May 2003](../../sources/christian-list-the-impossibility-of-a-paretian-republican-revised-may-2003.json)
* [Peter J. Hammond, Game Forms versus Social Choice Rules as Models of Rights](../../sources/peter-j-hammond-game-forms-versus-social-choice-rules-as-models-of-rights.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
