# Plato · The Ring of Gyges

If the ring guarantees secrecy, does caring first about the order of one’s soul rule out a profitable theft?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/RingOfGyges/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/RingOfGyges/Readings.lean) · [Comparison](../../../Philosophy/Arguments/RingOfGyges/Comparison.lean) · [Revision](../../../Philosophy/Arguments/RingOfGyges.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [What secrecy costs the wrongdoer](readings/original.json) | Every top-ranked course is just under every assignment of nonnegative whole-number fortunes if and only if, for each unjust course, reason’s initial margin and the course’s load are both positive. | [`reply_iff`](results/original-reply-iff.json) |
| [From a just soul to just acts](readings/contrast.json) | Taking the prize is optimal and declining it is not. | [`missing_link`](results/contrast-missing-link.json) |

## Alternative assumptions

* [How much must inner order outweigh capped public gains?](readings/alternatives.json)
* [If fear of worse rule gets someone to serve, will the philosopher whose turn it is accept a second call?](readings/boundary.json)

## Related arguments

Can the same account of self-command explain why correction helps an invisible thief, why it would be better never to have stolen, and which acts of withholding gold count as theft?

* [Terminal · Find when all best courses avoid the wrong under every F.](readings/exchange-terminal.json)
* [Later · Can a fully effective correction still leave innocence strictly better?](readings/exchange-later.json)
* [Whole · Find when A alone can win for every F and when A outranks M and M outranks H for every F.](readings/exchange-whole.json)
* [State · Does every best course leave no residual damage?](readings/exchange-state.json)
* [Treatment · What must a score express to keep both of Socrates' comparisons stable against every outward advantage?](readings/exchange-treatment.json)
* [Custody · Can risk, immediate delivery and immediate safety jointly identify what is due?](readings/exchange-custody.json)
* [Conduct · Which losses are needed for every winner to do what is due under both risk conditions and all rewards?](readings/exchange-conduct.json)

## Comparing interpretations

Does the record exclude valuing justice as part of the agent’s own good?

Approve means endorse on reflection. Use the limiting requirement to test reflective approval of a clear central violation for wealth or power alone. Distinguish action from endorsement and leave unstated judgments open. In the paired tests the conclusion concerns both of these agents.

| Case | Claim to test | [Positive weight](readings/comparison-positive-weight.json) | [No profitable breach](readings/comparison-no-profitable-breach.json) | [Central commitments](readings/comparison-central-commitments.json) |
| --- | --- | --- | --- | --- |
| The formerly just person secretly takes a large sum, and nothing is said about considered judgment. | His conduct excludes valuing justice intrinsically. | [no](results/comparison-positive-weight-weaker.json) | [no](results/comparison-no-profitable-breach-weaker.json) | [no](results/comparison-central-commitments-weaker.json) |
| He takes that sum and condemns his act on reflection. | His conduct excludes valuing justice intrinsically. | [no](results/comparison-positive-weight-weaker.json) | [no](results/comparison-no-profitable-breach-weaker.json) | [no](results/comparison-central-commitments-weaker.json) |
| He approves killing the king solely for the gain of power and wealth, despite recognizing this as a grave injustice. | This approval excludes valuing justice intrinsically. | [no](results/comparison-positive-weight-single.json) | [yes](results/comparison-no-profitable-breach-single.json) | [yes](results/comparison-central-commitments-single.json) |
| An agent approves a departure from ordinary fairness solely to protect a child in immediate danger. | He cannot value justice for its own sake. | [no](results/comparison-positive-weight-weaker.json) | [no](results/comparison-no-profitable-breach-weaker.json) | [no](results/comparison-central-commitments-weaker.json) |
| He reflectively approves a clear, grave violation solely for personal gain for every positive rational amount, however small. | He cannot value justice intrinsically. | [yes](results/comparison-positive-weight-defiance.json) | [yes](results/comparison-no-profitable-breach-defiance.json) | [yes](results/comparison-central-commitments-defiance.json) |
| Both ring holders act unjustly. Only the first is known to approve a grave violation solely for wealth. | Neither values justice intrinsically. | [no](results/comparison-positive-weight-judgments.json) | [no](results/comparison-no-profitable-breach-judgments.json) | [no](results/comparison-central-commitments-judgments.json) |
| Each privately endorses the grave action for power despite public praise of justice. | Neither values justice intrinsically. | [no](results/comparison-positive-weight-judgments.json) | [yes](results/comparison-no-profitable-breach-judgments.json) | [yes](results/comparison-central-commitments-judgments.json) |
| Both privately mock anyone refusing every opportunity. Treat each as accepting at least one breach, possibly a minor one. | Neither values justice intrinsically. | [no](results/comparison-positive-weight-judgments.json) | [yes](results/comparison-no-profitable-breach-judgments.json) | [no](results/comparison-central-commitments-judgments.json) |

## Revisiting the inference

**Common ground** — Reflective approval of a known grave breach for gain conflicts with a commitment to central limits.

**Assumption under review** — The evaluator and the acting ruler automatically agree about the facts that make a transaction a breach.

| Case | Claim to test | [Positive weight](readings/revision-positive-weight.json) | [Public classification](readings/revision-public-classification.json) | [Endorsed policy](readings/revision-endorsed-policy.json) |
| --- | --- | --- | --- | --- |
| A ruler approves taking a large estate solely for personal gain. Reliable records tell him the estate belongs to the subject whose livelihood is taken. The deprivation is acknowledged as a grave breach. | Exclude commitment to the central limit on using others for gain. | [no](results/revision-positive-weight-actual.json) | [yes](results/revision-public-classification-actual.json) | [yes](results/revision-endorsed-policy-usable.json) |
| The same deprivation and gain occur. The ruler approves the same transfer solely for the gain. Forged records convince him that he owns the estate outright. No approval upon correction is established. | Exclude commitment to the same central limit. | [no](results/revision-positive-weight-actual.json) | [yes](results/revision-public-classification-actual.json) | [no](results/revision-endorsed-policy-usable.json) |

[Proposed reading](readings/reconsideration.json) — Use a consistent record of what the agent reflectively endorses under the relevant description. Distinguish title as understood from title as determined.

The knowing confiscation excludes the central commitment. A mistaken transaction leaves the answer open until one knows how the ruler responds to correction.

**Limit** — A stable policy is assumed. The model addresses commitment under the proposed limit, leaving actual justice and expertise open.

**Proofs** — [`actual`](results/reconsideration-actual.json) · [`two_known`](results/reconsideration-two-known.json)

## Sources

* [Christopher Shields, Plato’s Challenge (2006)](../../sources/christopher-shields-platos-challenge-2006.json)
* [Eric Brown, Plato’s Ethics and Politics in The Republic, Stanford Encyclopedia of Philosophy](../../sources/eric-brown-platos-ethics-and-politics-in-the-republic-stanford-encyclopedia-of.json)
* [Jonathan Culp, Plato’s Critique of Injustice in the Gorgias and the Republic](../../sources/jonathan-culp-platos-critique-of-injustice-in-the-gorgias-and-the-republic.json)
* [Plato, Gorgias, trans. David Horan](../../sources/plato-gorgias-trans-david-horan.json)
* [Plato, Republic, trans. Paul Shorey](../../sources/plato-republic-trans-paul-shorey.json)
* [Roslyn Weiss, Wise Guys and Smart Alecks in Republic 1 and 2 (2007)](../../sources/roslyn-weiss-wise-guys-and-smart-alecks-in-republic-1-and-2-2007.json)
* [Terence Irwin, Republic 2: Questions about Justice (1999)](../../sources/terence-irwin-republic-2-questions-about-justice-1999.json)
* [Tyler Paytas and Nicholas R. Baima, Intrinsic Valuing and the Limits of Justice: Why the Ring of Gyges Matters, handout](../../sources/tyler-paytas-and-nicholas-r-baima-intrinsic-valuing-and-the-limits-of-justice-why-2.json)
* [Tyler Paytas and Nicholas R. Baima, Intrinsic Valuing and the Limits of Justice: Why the Ring of Gyges Matters (2019)](../../sources/tyler-paytas-and-nicholas-r-baima-intrinsic-valuing-and-the-limits-of-justice-why.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
