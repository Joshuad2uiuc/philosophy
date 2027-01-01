# Popper · Falsifiability

Can a finite sequence of tests settle whether every case passes when there are infinitely many cases?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Falsifiability/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Falsifiability/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Falsifiability/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Falsifiability.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [An unrestricted law](readings/original.json) | A single finite plan can correctly decide in every possible world whether all cases pass if and only if some finite list contains every case in the domain. | [`adaptive_decision_iff`](results/original-adaptive-decision-iff.json) |
| [A law linking the cases](readings/contrast.json) | Case zero passes if and only if the law holds. | [`persistent_shortcut`](results/contrast-persistent-shortcut.json) |

## Alternative assumptions

* [Does perpetual repeatability of failures allow a finite decision?](readings/alternatives.json)
* [What must an instrument establish before one contrary reading refutes a law?](readings/boundary.json)

## Related arguments

When a law has been contradicted, how much of the contradiction had to appear in any single observation?

* [Geometry · Could two permitted sets of positions jointly refute the law?](readings/exchange-geometry.json)
* [Instrument · Would repeating the same reported measurements establish this conflict?](readings/exchange-instrument.json)
* [Documents · Can earlier reports force a violation without singling out any bird or requiring a new sighting?](readings/exchange-documents.json)
* [Joint · When will testimony on individually permitted positions suffice?](readings/exchange-joint.json)
* [Line · Is four really a lower bound when a triple can lie on one line?](readings/exchange-line.json)
* [Groups · Does the decision result survive when one test means one group?](readings/exchange-groups.json)

## Comparing interpretations

Is there a basis here for counting the tested theory as falsified in scientific practice?

Yes requires a conflict with the theory under every retained reading of the evidence and corroboration of a testable effect yielding such a conflict. Treat the other conditions of acceptance as met. No withholds this conclusion. Unless stated otherwise the law and initial conditions are settled for the test, an overloaded thread must break, the observed holding is confirmed as a reproducible effect under those conditions, and no successor theory is available.

| Case | Claim to test | [Logical exclusion](readings/comparison-logical-exclusion.json) | [Progressive successor](readings/comparison-progressive-successor.json) | [Corroborated conflict](readings/comparison-corroborated-conflict.json) | [Anticipated excess](readings/comparison-anticipated-excess.json) |
| --- | --- | --- | --- | --- | --- |
| A single accepted instance of an overloaded thread holding. No lower-level empirical hypothesis about a repeatable effect has been corroborated. | Count the theory as falsified. | [yes](results/comparison-logical-exclusion-laboratory.json) | [no](results/comparison-progressive-successor-laboratory.json) | [no](results/comparison-corroborated-conflict-laboratory.json) | [no](results/comparison-anticipated-excess-renewed.json) |
| The default corroborated effect. No replacement available. | Count the theory as falsified. | [yes](results/comparison-logical-exclusion-laboratory.json) | [no](results/comparison-progressive-successor-laboratory.json) | [yes](results/comparison-corroborated-conflict-laboratory.json) | [no](results/comparison-anticipated-excess-renewed.json) |
| Repeated instrument signals. One retained interpretation reports an overloaded thread holding. The other consistently indicates a normal result. Only the signal pattern is corroborated. | Count the theory as falsified. | [no](results/comparison-logical-exclusion-laboratory.json) | [no](results/comparison-progressive-successor-laboratory.json) | [no](results/comparison-corroborated-conflict-laboratory.json) | [no](results/comparison-anticipated-excess-renewed.json) |
| For the universal about black ravens, a testable claim about a particular family of white ravens at the zoo has been corroborated. No successor. | Count the universal as falsified. | [yes](results/comparison-logical-exclusion-limited.json) | [no](results/comparison-progressive-successor-limited.json) | [yes](results/comparison-corroborated-conflict-limited.json) | [no](results/comparison-anticipated-excess-renewed.json) |
| The default effect plus a rival retaining the unrefuted content and predicting a further surprising result that is corroborated. | Count the theory as falsified. | [yes](results/comparison-logical-exclusion-competitors.json) | [yes](results/comparison-progressive-successor-competitors.json) | [yes](results/comparison-corroborated-conflict-competitors.json) | [yes](results/comparison-anticipated-excess-renewed.json) |
| The default effect plus a rival retaining earlier successes but accommodating just this known result by an exception and yielding no additional predictions. | Count the theory as falsified. | [yes](results/comparison-logical-exclusion-competitors.json) | [no](results/comparison-progressive-successor-competitors.json) | [yes](results/comparison-corroborated-conflict-competitors.json) | [no](results/comparison-anticipated-excess-renewed.json) |
| The default effect plus a successor retaining the unrefuted content with further predictions still untested. No additional result is corroborated. | Count the theory as falsified. | [yes](results/comparison-logical-exclusion-competitors.json) | [no](results/comparison-progressive-successor-competitors.json) | [yes](results/comparison-corroborated-conflict-competitors.json) | [no](results/comparison-anticipated-excess-renewed.json) |
| The default effect plus a rival with a novel corroborated result that gives up a separate unrefuted prediction outside observational tolerance. | Count the theory as falsified. | [yes](results/comparison-logical-exclusion-competitors.json) | [no](results/comparison-progressive-successor-competitors.json) | [yes](results/comparison-corroborated-conflict-competitors.json) | [no](results/comparison-anticipated-excess-renewed.json) |
| No violation of the old predictions. A new theory retains them and predicts a surprising result beyond their scope, now corroborated. | Count the old theory as falsified. | [no](results/comparison-logical-exclusion-competitors.json) | [yes](results/comparison-progressive-successor-competitors.json) | [no](results/comparison-corroborated-conflict-competitors.json) | [yes](results/comparison-anticipated-excess-renewed.json) |

## Revisiting the inference

**Common ground** — An eligible successor preserves unrefuted successes and has corroborated excess content. A supported conflict can separately count against the old rule.

**Assumption under review** — Drop the presumption that an already observed anomaly could only have been fitted after the fact. Compare the role of the datum while keeping its date fixed.

| Case | Claim to test | [Temporal novelty](readings/revision-temporal-novelty.json) | [Supported conflict](readings/revision-supported-conflict.json) | [Independent calibration](readings/revision-independent-calibration.json) | [Independent menu](readings/revision-independent-menu.json) |
| --- | --- | --- | --- | --- | --- |
| An old prediction failed reproducibly before the rival was announced. The rival preserves all unrefuted successes. Other calibrations already force the rival's correct value for that anomaly. No other excess is corroborated. | The anomaly can count as independent excess support for the proposed replacement. | [no](results/revision-temporal-novelty-chronological.json) | [yes](results/revision-supported-conflict-chronological.json) | [yes](results/revision-independent-calibration-calibration-test.json) | [yes](results/revision-independent-menu-retest.json) |
| Same dates, supported failure and final successful predictions. Two settings agree on every other calibration and disagree about the anomaly. The rival's free parameter was fixed using that very observation. No other excess is corroborated. | The anomaly can count as independent excess support for the proposed replacement. | [no](results/revision-temporal-novelty-chronological.json) | [yes](results/revision-supported-conflict-chronological.json) | [no](results/revision-independent-calibration-calibration-test.json) | [no](results/revision-independent-menu-retest.json) |

[Proposed reading](readings/reconsideration.json) — For independent support from an old anomaly, compare what a separately fixed family predicts without fitting to that datum.

The same final prediction supports the framework under independent calibration while the old law fails in both tests.

**Limit** — The candidate space is supplied. Partial evidence for a range can survive when the exact value remains unsettled.

**Proofs** — [`chronological`](results/reconsideration-chronological.json) · [`returned`](results/reconsideration-returned.json)

## Sources

* [Allan Franklin and Slobodan Perovic, Experiment in Physics, Stanford Encyclopedia of Philosophy](../../sources/allan-franklin-and-slobodan-perovic-experiment-in-physics-stanford-encyclopedia-of.json)
* [Clark Glymour and Frederick Eberhardt, Hans Reichenbach, Stanford Encyclopedia of Philosophy](../../sources/clark-glymour-and-frederick-eberhardt-hans-reichenbach-stanford-encyclopedia-of.json)
* [David Corfield, Bernhard Schölkopf and Vladimir Vapnik, Falsificationism and Statistical Learning Theory (2009)](../../sources/david-corfield-bernhard-scholkopf-and-vladimir-vapnik-falsificationism-and.json)
* [Imre Lakatos, Falsification and the Methodology of Scientific Research Programmes (1970)](../../sources/imre-lakatos-falsification-and-the-methodology-of-scientific-research-programmes.json)
* [John Earman, Bayes or Bust? (1992)](../../sources/john-earman-bayes-or-bust-1992.json)
* [John Worrall, Prediction and Accommodation Revisited (2014)](../../sources/john-worrall-prediction-and-accommodation-revisited-2014.json)
* [Karl Popper, The Logic of Scientific Discovery](../../sources/karl-popper-the-logic-of-scientific-discovery.json)
* [Pierre Duhem, La théorie physique (1906)](../../sources/pierre-duhem-la-theorie-physique-1906.json)
* [Roberta Corvi, An Introduction to the Thought of Karl Popper](../../sources/roberta-corvi-an-introduction-to-the-thought-of-karl-popper.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
