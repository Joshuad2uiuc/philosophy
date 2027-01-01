# Does a unique physical future leave room to do otherwise?

**Yes, on Christian List’s reading of possibility.** Two physical histories can each have a unique continuation and still tell the same story about an agent up to a given time. What the agent does next can differ between those histories. That result depends on which differences the description of the agent preserves and what counts as the action.

## Two paths through the same past

[List’s Figures 1 and 2](https://personal.lse.ac.uk/list/PDF-files/Freewill.pdf#page=16) show six physical histories over five times. We encode each physical point by its path and time. A shared physical past therefore identifies a single path. This [determinism](../Catalog/agency/physical-determinism.json) follows from how we represent the lines in the diagram. It gives no independent evidence for an underlying physical law. Several points can sit in the same rectangular cell. List takes each cell to represent one state at the level of the agent and their environment. We number the five columns from the left, excluding the time labels.

| Physical path | Time 1 | Time 2 | Time 3 | Time 4 | Time 5 |
| --- | --- | --- | --- | --- | --- |
| h1 | 3 | 2 | 2 | **1** | — |
| h2 | 3 | 2 | 2 | **2** | 1 |
| h3 | 3 | 3 | 3 | 3 | 2 |
| h4 | 4 | 4 | 4 | 4 | 3 |
| h5 | 4 | 4 | 4 | 4 | 4 |
| h6 | 4 | 4 | 4 | 5 | 5 |

The dashed line for h1 exits the grid. The proofs allow its endpoint to remain outside or to take any of the five column values. The split happens earlier.

At time 3 on h1, the physical past permits only h1. The agential past is **3, 2, 2**. Exactly h1 and h2 have that past. Suppose doing X means reaching column 1 at time 4. Then h1 gives X and h2 gives its omission. [`List.figures`](../Catalog/agency/figures.json) proves physical determinism, the physical necessity of X on h1 and both agential possibilities. It follows that one cannot freely transfer necessities from one level to the other.

**Try h4.** At time 3, h4, h5 and h6 all have the agential past 4, 4, 4. At time 4, h6 moves to column 5. At time 5, h4 and h5 separate too. The [executable filter](../Philosophy/Agency/Continuations.lean) compares every observation through the selected time. [`mem_physical`](../Catalog/agency/mem-physical.json) and [`mem_agential`](../Catalog/agency/mem-agential.json) prove that it returns exactly the tracks allowed by each definition of a shared past. [`endpoint_irrelevant`](../Catalog/agency/endpoint-irrelevant.json) shows why the dash is harmless for these lists. By time 4, h1 already has a unique projected past.

**Change the action description.** Suppose either of the two leftmost columns counts as performing the action. Both paths now give the same answer. [`List.coarse_action`](../Catalog/agency/coarse-action.json) shows why a split alone cannot establish the possibility of omitting a particular action. Even with the first reading of X, the figure leaves open whether the agent could secure the result by trying. [List discusses this additional requirement in §4 n. 32](https://personal.lse.ac.uk/list/PDF-files/Freewill.pdf#page=18).

[Figure assumptions](../Catalog/agency/figures-reading.json) · [Lean model](../Philosophy/Agency/List.lean)

## When can a description permit a split?

Let `σ` give a single higher-level label to each physical state. Keep this map fixed and allow the family of admissible histories to vary. Project each complete physical history one time at a time. A projected history needs one physical history behind it all the way through. Joining pieces of unrelated paths could invent options.

[`Histories.can_split_iff`](../Catalog/agency/can-split-iff.json) proves our finite version of an existence question. **Some deterministic family can split in projection after time t exactly when all three conditions hold.**

1. Two distinct physical states share a label.
2. At least two different labels occur.
3. There is a time after t.

To see why the conditions suffice, keep two physical paths in the distinct states with the shared label through t. Then put them in states with different labels. Their physical pasts always distinguish them. Conversely, a projected split needs a later difference and an earlier physical difference hidden by a shared label. A map that calls everything the same thing satisfies the first condition and fails the second.

This construction chooses histories. It does not promise that a particular law generates them. For a **fixed** deterministic family, [`Histories.transfer_iff_no_split`](../Catalog/agency/transfer-iff-no-split.json) applies the [consequence argument’s earlier test](../Philosophy/Arguments/ConsequenceArgument/Reconstruction.lean) for transferring necessity. Every claim about a projected history transfers at time t exactly when the projected histories never split after a shared past through t.

[History assumptions](../Catalog/agency/histories-reading.json) · [Lean definitions and proofs](../Philosophy/Agency/Histories.lean)

## What does multiple realization contribute?

[List’s §5 n. 36](https://personal.lse.ac.uk/list/PDF-files/Freewill.pdf#page=19) points to Fodor and Putnam and qualifies his claim about realistic reduction. [Fodor, pp. 110–112](https://home.csulb.edu/~cwallis/382/readings/482/fodor.disunity.1974.pdf#page=15), distinguishes grouping physical kinds together from explaining how their instances behave. [Putnam, pp. 127–129](https://public.econ.duke.edu/~kdh9/Source%20Materials/Zurich%20Papers/Putnam_Philosophy_and_Mental_life_English_Article.pdf#page=2), considers machines made from different materials that preserve the same functional organization.

The library’s [earlier machine](../Philosophy/Arguments/MultipleRealizability/Reconstruction.lean) has two designs. A wire setting that signals an alarm in one design means quiet in the other. The earlier proof shows that no single design and wire pair picks out every alarm. Because each pair does determine whether the alarm is on, [`Realization.Machine.multiple_alarm`](../Catalog/agency/multiple-alarm.json) obtains distinct physical realizers. Both alarm values occur. The existence result now gives [a family with opposite later alarm outcomes](../Catalog/agency/alternative-alarm.json).

**Keep the same alarm and restore the machine’s update rule.** The [next alarm](../Catalog/agency/next-alarm.json) equals the current damage input, whatever the machine’s design or memory. With the same input stream, even two machines that start with different alarms agree after the first step. If they share an alarm past, they also agree at the start. So [the alarm cannot split](../Catalog/agency/no-alarm-split.json) under this rule and a common input stream. The choice of admissible paths explains the difference.

The complete functional role records the alarm and learned response. Distinct physical states can share that role. Given the same input, they acquire the same next role. This persists over the entire input stream. [`Histories.FixedInput.role_handoff`](../Catalog/agency/role-handoff.json) holds the role map fixed throughout the comparison. It permits a split under **some** dynamics, yet its projected histories stay deterministic under **these** dynamics.

[Realization assumptions](../Catalog/agency/realization-reading.json) · [Machine assumptions](../Catalog/agency/machine-reading.json) · [Lean bridge](../Philosophy/Agency/Realization.lean)

## Can a whole history reveal more than its past?

In [§9 n. 20 of his 2019 manuscript](https://personal.lse.ac.uk/list/PDF-files/ConsequenceArgumentAristotelianSociety.pdf#page=19), List distinguishes propositions about physical histories from propositions about agential histories. We ask when one can represent the other. [`Expression.pullback_iff`](../Catalog/agency/pullback-iff.json) gives the test. If two physical histories yield the same **complete** agential history, the physical claim must have the same truth value on both. This condition also suffices when arbitrary sets of histories can represent claims.

In the six paths above, times 4 and 5 together identify the original physical path. So every physical claim about these paths has a representative, even though the first three times leave X open. Such a representation may require information unavailable to the agent at time 3.

**An extra test of our own** adds a seventh physical path with a private tag. Its entire projection duplicates h1. Three physical paths now share the agential past 3, 2, 2. The tag distinguishes two of them, yet no claim about their projected histories can express it. [`Expression.Extra.preserved_split`](../Catalog/agency/preserved-split.json) uses the figure result to show that physical determinism and both options for X survive.

[Translation assumptions](../Catalog/agency/expression-reading.json) · [Lean proof](../Philosophy/Agency/Expression.lean) · [Client tests](../Tests/Agency.lean) · [Catalog records](../Catalog/agency/)

The declarations use the namespace `Philosophy.Agency`. The library’s reconstruction, tests and guide were developed with AI assistance. The interpretations of X, the finite criterion and the extra tagged path are modeling choices. The proofs leave the empirical adequacy of the agential descriptions and the philosophical sufficiency of modal alternatives open.
