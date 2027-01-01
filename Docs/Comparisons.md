# When does an objection reach a proof?

Try [Kant on Descartes](#kant-cancellation-descartes) and [Kant on Leibniz](#kant-cancellation-leibniz). The first asks where the proof obtains a possible example. The second tests an attempt to supply one. Then [use Leibniz’s result as a premise in Descartes](Perfections.md) and check how much that solution assumes.

## Reading the comparisons

The first table pairs six objections with five arguments or variants. The second applies [three questions from Bulgakov](#bulgakovs-tragedy-of-philosophy) to three philosophers. The third tests a shared step in [two solutions to Sleeping Beauty](#the-monday-announcement). A cell links to a specific test. Its record links the result to a reading by ID. The linked Lean propositions fix the assumptions. Assigning a label to a test is an interpretive judgment.

| Label | How to read it |
| --- | --- |
| Step fails | A weaker premise leaves a counterexample, or the extra denial removes support for a step. |
| Premise | The proof can go through at a price. Inspect which assumption is doing the work. |
| Survives | The target still follows or the two claims coexist in a model. Read the stated scope. |
| Scope | The attack changes the question, a comparison class or the required sense of a term. |
| Conflict | The extra demand and specified premises cannot hold together. Either side might be revised. |

A lost derivation leaves the truth of its conclusion open. A conflict involving an extra premise does not establish a contradiction within the original argument.

## Ontological arguments

Each comparison fixes its own language. [Anselm II, Descartes and Leibniz](DivineExistence.md) compare an imagined improvement, a single enduring bearer and the joint compatibility of perfections. [Scott’s two readings](Ontological.md) quantify over properties. The full range can isolate any person at any world. The restricted tests vary which predicates may enter the quantifiers. The same range applies to the definitions and postulates within each test.

A preliminary check matters. In the [manuscript reconstruction](../Philosophy/Arguments/Ontological/ScottKB.lean), allowing an essence which its bearer lacks lets the empty property qualify. The inconsistent premises are set aside before these comparisons. Scott requires possession of an essence. The [kalām argument](DivineExistence.md) concerns a beginning and cause, so it is outside this ontological comparison.

**Historical scope.** Gaunilo answers Anselm. Cleanthes in Hume’s *Dialogues* answers Demea. Kant discusses the broadly Cartesian family. [Ian Proops](https://doi.org/10.1111/nous.12041) argues that Kant’s real predicate criticism specifically targets Leibniz. Transferring the objections to other targets is our experiment. [Nicholas Stang](https://phil971-2022.colinmclear.net/materials/readings/stang-real-predicates.pdf) motivates asking which possible bearers a feature separates. [Ralf Bader](https://homeweb.unifr.ch/BaderR/Pub/Predicates%20%28R.%20Bader%29.pdf) questions that test. [Koons, §3](https://robkoons.net/uploads/1/3/5/2/135276253/art_koons__sobelongodel_sontologicalproof_l.pdf#page=9) motivates restricting properties. The prior [Isabelle/HOL development](https://isa-afp.org/entries/GoedelGod.html) and [Benzmüller and Scott](https://doi.org/10.1007/s00605-025-02078-x) inform the modal comparison.

| Reading | Anselm | Descartes | Leibniz | Scott · full | Scott · restricted |
| --- | --- | --- | --- | --- | --- |
| Gaunilo · The hearer | [Step fails](#gaunilo-understanding-anselm) | [Premise](#gaunilo-understanding-descartes) | [Survives](#gaunilo-understanding-leibniz) | [Premise](#gaunilo-understanding-scott) | [Premise](#gaunilo-understanding-restricted) |
| Gaunilo · The lost island | [Scope](#gaunilo-island-anselm) | [Scope](#gaunilo-island-descartes) | [Scope](#gaunilo-island-leibniz) | [Premise](#gaunilo-island-scott) | [Premise](#gaunilo-island-restricted) |
| Kant · Withdrawing the subject | [Premise](#kant-cancellation-anselm) | [Premise](#kant-cancellation-descartes) | [Step fails](#kant-cancellation-leibniz) | [Premise](#kant-cancellation-scott) | [Premise](#kant-cancellation-restricted) |
| Kant · Existence as a predicate | [Scope](#kant-determination-anselm) | [Survives](#kant-determination-descartes) | [Premise](#kant-determination-leibniz) | [Scope](#kant-determination-scott) | [Scope](#kant-determination-restricted) |
| Hume · An empty alternative | [Scope](#hume-empty-alternative-anselm) | [Step fails](#hume-empty-alternative-descartes) | [Survives](#hume-empty-alternative-leibniz) | [Conflict](#hume-empty-alternative-scott) | [Conflict](#hume-empty-alternative-restricted) |
| Hume · One loss at a time | [Survives](#hume-separate-loss-anselm) | [Conflict](#hume-separate-loss-descartes) | [Survives](#hume-separate-loss-leibniz) | [Scope](#hume-separate-loss-scott) | [Survives](#hume-separate-loss-restricted) |

### Gaunilo · The hearer

Gaunilo asks how the hearer gets from familiar words to an adequate conception of the thing described. The later comparisons ask what warrants treating several features as one possible nature.

[Gaunilo, In Behalf of the Fool, and Anselm, Reply](https://sourcebooks.web.fordham.edu/basis/anselm-gaunilo.asp) · Gaunilo §§4–5 and Anselm’s Apologetic VIII, trans. Sidney Norton Deane (1903, reprinted 1926).

Anselm’s reply appeals to our ability to ascend from lesser goods. Try that reply on a scale with no largest value.

<a id="gaunilo-understanding-anselm"></a>

**Anselm · Step fails**

Hearing the words can leave the comparison without a highest candidate.

In the ascending example the hearer can picture each numbered good. The next is always better. Both premises about imagining and ranking an improvement hold, yet there is no highest good. Anselm appeals to ascent from lesser goods. If that ascent yields a maximal content, the original proof of its realization goes through.

[`Philosophy.Critiques.Ontological.Gaunilo.hearing_anselm`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L35) · [Record](../Catalog/critiques/ontological/results/gaunilo-understanding-anselm.json)

<a id="gaunilo-understanding-descartes"></a>

**Descartes · Premise**

The Cartesian reading must justify one possible bearer of all the features.

Grant even the stated clarity premise. One candidate endures but lacks wisdom. The wise candidate exists only elsewhere. Each feature has an instance, yet their combination has none. The model treats clarity as a separate premise. If perceiving a genuine nature guarantees a possible instance, the other assumptions carry it to actuality.

[`Philosophy.Critiques.Ontological.Gaunilo.hearing_descartes`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L53) · [Record](../Catalog/critiques/ontological/results/gaunilo-understanding-descartes.json)

<a id="gaunilo-understanding-leibniz"></a>

**Leibniz · Survives**

Leibniz supplies a separate argument for joint possibility.

His analysis requires every incompatibility to reveal an opposition or a feature with parts. His perfections rule out both. Merely checking pairs fails when three features each exclude a different one of three candidates. The example challenges the weaker test. Whether the two sources of conflict exhaust all possibilities remains open.

[`Philosophy.Critiques.Ontological.Gaunilo.hearing_leibniz`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L68) · [Record](../Catalog/critiques/ontological/results/gaunilo-understanding-leibniz.json)

<a id="gaunilo-understanding-scott"></a>

**Scott · full · Premise**

Scott needs the premise that having every positive property is itself positive.

Call a property positive if two of three people have it. Every pair of positive properties shares a bearer, yet each person misses the property of being someone else. The other axioms and symmetry still hold. With the omitted premise restored, Scott derives possible and necessary existence without appealing to what a hearer grasps.

[`Philosophy.Critiques.Ontological.Gaunilo.hearing_scott`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L81) · [Record](../Catalog/critiques/ontological/results/gaunilo-understanding-scott.json)

<a id="gaunilo-understanding-restricted"></a>

**Scott · restricted · Premise**

Admitting a description into the vocabulary does not make it positive.

Use two connected worlds where each admitted property stays fixed for each person. Call a property positive if two of three people have it. Every positive pair has a joint bearer. Each person still lacks some positive property. Only the axiom declaring Godlikeness positive fails among the restricted Scott axioms. The test concerns joint possibility, leaving a hearer’s understanding open.

[`Philosophy.Critiques.Ontological.Restricted.hearing`](../Philosophy/Critiques/Ontological/Restricted.lean#L100) · [Record](../Catalog/critiques/ontological/results/gaunilo-understanding-restricted.json)


### Gaunilo · The lost island

Gaunilo tries the reasoning on a land richer than all others. Anselm asks whether the whole inference transfers. The later comparisons test what changes when a description is restricted to one kind.

[Gaunilo, In Behalf of the Fool, and Anselm, Reply](https://sourcebooks.web.fordham.edu/basis/anselm-gaunilo.asp) · Gaunilo §6 and Anselm’s Apologetic III and V, trans. Sidney Norton Deane (1903, reprinted 1926).

The island is Gaunilo’s parody of Anselm. A parallel argument must preserve the kind of thing being compared.

<a id="gaunilo-island-anselm"></a>

**Anselm · Scope**

The best land can be absent if its imagined improvement lies outside the class of lands.

For the best land, requiring a better land only if it is absent is equivalent here to assuming it exists. A stronger rule says every counterpart of any land must be land. With the original comparison premises, that rule proves the best land exists. Two tests keep the best land real and a lesser land absent. Changing only the counterparts makes the missing land’s rival either the best land or a good outside the class. Only the first test preserves the kind.

[`Philosophy.Critiques.Ontological.Gaunilo.island_boundary`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L222) · [Record](../Catalog/critiques/ontological/results/gaunilo-island-anselm.json)

- [`Philosophy.Critiques.Ontological.Gaunilo.Lands.stays_iff_realized`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L129)
- [`Philosophy.Critiques.Ontological.Gaunilo.Lands.parity_of_preserves`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L143)

<a id="gaunilo-island-descartes"></a>

**Descartes · Scope**

Adding necessary existence to a description can cost it its only possible bearer.

The sole candidate with the distinguishing feature exists only in another situation. It meets the weaker description there. Add necessary existence while holding the candidates fixed and neither candidate qualifies anywhere. The example uses a contingent feature as an analogy. To repeat the Cartesian proof the stronger description must still have a possible instance.

[`Philosophy.Critiques.Ontological.Gaunilo.island_descartes`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L272) · [Record](../Catalog/critiques/ontological/results/gaunilo-island-descartes.json)

<a id="gaunilo-island-leibniz"></a>

**Leibniz · Scope**

A bearer can retain every perfection while losing its coastline.

In two situations the rich candidate always exists. The coastline is a limited feature. All the original assumptions hold whether it disappears here or stays. The full island description has an actual instance exactly when it stays. This model treats the coastline as limited. Leibniz’s rule for retaining perfections cannot by itself preserve such a feature.

[`Philosophy.Critiques.Ontological.Gaunilo.island_leibniz`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L325) · [Record](../Catalog/critiques/ontological/results/gaunilo-island-leibniz.json)

<a id="gaunilo-island-scott"></a>

**Scott · full · Premise**

Adding an island condition to Godlikeness preserves positivity exactly when the island condition itself is positive.

Under Scott’s axioms and symmetry, a property is positive exactly when a Godlike individual has it. The island condition can be true of someone else alone and so fail that test. With all properties available, symmetry and axioms A1a, A2 and A5 make each world accessible only to itself. Necessary existence here reaches no distinct world.

[`Philosophy.Critiques.Ontological.Gaunilo.island_scott`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L356) · [Record](../Catalog/critiques/ontological/results/gaunilo-island-scott.json)

- [`Philosophy.Critiques.Ontological.Gaunilo.island_test`](../Philosophy/Critiques/Ontological/Gaunilo.lean#L377)
- [`Philosophy.Arguments.Ontological.ScottKB.diagonal`](../Philosophy/Arguments/Ontological/ScottKB.lean#L179)

<a id="gaunilo-island-restricted"></a>

**Scott · restricted · Premise**

For an admitted island condition, adding it to Godlikeness preserves positivity exactly when that condition is positive.

The admitted conjunction then has a bearer at each accessible world. In the swapping model the condition of being the other individual always has an instance but fails positivity. A tag naming a fixed island can fall outside the range. The first bearer keeps its name when it loses Godlikeness, so the qualified description can become empty.

[`Philosophy.Critiques.Ontological.Restricted.island`](../Philosophy/Critiques/Ontological/Restricted.lean#L133) · [Record](../Catalog/critiques/ontological/results/gaunilo-island-restricted.json)

- [`Philosophy.Critiques.Ontological.Restricted.island_limit`](../Philosophy/Critiques/Ontological/Restricted.lean#L163)


### Kant · Withdrawing the subject

A definition can settle what any instance would be like while leaving open whether there is one. What prevents us from withdrawing every instance?

[Immanuel Kant, Critique of Pure Reason (1781/1787), translated by Paul Guyer and Allen W. Wood (1998)](https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/5/25851/files/2017/09/kant-first-critique-cambridge-1m89prv.pdf#page=577) · Transcendental Dialectic, Book II, Chapter III, Section IV, A593–598/B621–626, especially A596/B624 note, and A601–602/B629–630.

Removing an instance and denying a predicate of an existing subject have different consequences.

<a id="kant-cancellation-anselm"></a>

**Anselm · Premise**

Withdrawal preserves the idea but breaks the comparison about greatness.

Remove the highest candidate’s actual instances. The thinker still understands it, can picture it and cannot picture its absence. The claim that an imagined real counterpart would outrank it now fails. This retrospective test of Proslogion II leaves the proof intact if the ranking has independent support.

[`Philosophy.Critiques.Ontological.Kant.Cancellation.anselm`](../Philosophy/Critiques/Ontological/Kant.lean#L48) · [Record](../Catalog/critiques/ontological/results/kant-cancellation-anselm.json)

<a id="kant-cancellation-descartes"></a>

**Descartes · Premise**

The disputed step is whether a clear idea has a possible bearer.

One candidate always exists but lacks wisdom. Another is wise only at the alternative world and exists only there. Each perfection has a bearer, yet no one has both. With the other assumptions fixed, granting a joint possible bearer is equivalent to granting an actual one. Equivalence alone does not establish circular reasoning. Descartes appeals to clear perception of a genuine nature.

[`Philosophy.Critiques.Ontological.Kant.Cancellation.descartes`](../Philosophy/Critiques/Ontological/Kant.lean#L80) · [Record](../Catalog/critiques/ontological/results/kant-cancellation-descartes.json)

- [`Philosophy.Critiques.Ontological.Kant.Cancellation.realization_iff`](../Philosophy/Critiques/Ontological/Kant.lean#L70)

<a id="kant-cancellation-leibniz"></a>

**Leibniz · Step fails**

Even every finite test of compatibility can pass without a joint bearer.

Candidate n has every quality up to n. Any finite list fits its highest numbered candidate, but no number covers all qualities. Adding a candidate with every quality restores the conclusion. This tests a finite reading of the 1676 argument. Leibniz’s stronger reconstructed premise covers arbitrary collections and rules out the example.

[`Philosophy.Critiques.Ontological.Kant.Cancellation.leibniz`](../Philosophy/Critiques/Ontological/Kant.lean#L137) · [Record](../Catalog/critiques/ontological/results/kant-cancellation-leibniz.json)

<a id="kant-cancellation-scott"></a>

**Scott · full · Premise**

The definition survives cancellation. The axiom that Godlikeness is positive does not.

Count a property as positive if at least two of three individuals have it. Every positive property has an instance, yet no one has all of them. With the other positivity rules and symmetric access, the disputed axiom is equivalent to possible exemplification at every world. This is a retrospective test of Scott’s version. With all its axioms and symmetry the proof supplies an actual instance.

[`Philosophy.Critiques.Ontological.Kant.Cancellation.scott`](../Philosophy/Critiques/Ontological/Kant.lean#L179) · [Record](../Catalog/critiques/ontological/results/kant-cancellation-scott.json)

- [`Philosophy.Critiques.Ontological.Kant.Cancellation.possible_iff`](../Philosophy/Critiques/Ontological/Kant.lean#L165)

<a id="kant-cancellation-restricted"></a>

**Scott · restricted · Premise**

All Godlike instances can be withdrawn while necessary existence still counts as positive.

Keep the same two worlds, three individuals and admitted properties. Evaluating positivity at one designated person gives a bearer everywhere. Requiring two votes out of three removes every bearer and breaks the positivity of Godlikeness. The defining formula stays fixed. The interpretation of positivity changes. With all the restricted axioms restored, cancellation fails.

[`Philosophy.Critiques.Ontological.Restricted.cancellation`](../Philosophy/Critiques/Ontological/Restricted.lean#L180) · [Record](../Catalog/critiques/ontological/results/kant-cancellation-restricted.json)

- [`Philosophy.Critiques.Ontological.Restricted.possible_iff`](../Philosophy/Critiques/Ontological/Restricted.lean#L83)


### Kant · Existence as a predicate

Actual possession of a hundred thalers changes the owner’s wealth. Does it change what a hundred thalers are? Separate bare existence from necessary existence.

[Immanuel Kant, Critique of Pure Reason (1781/1787), translated by Paul Guyer and Allen W. Wood (1998)](https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/5/25851/files/2017/09/kant-first-critique-cambridge-1m89prv.pdf#page=580) · Transcendental Dialectic, Book II, Chapter III, Section IV, A598–601/B626–629, especially A599/B627.

The test of which instances a predicate separates follows a disputed reading of Kant. Compare Stang and Bader.

<a id="kant-determination-anselm"></a>

**Anselm · Scope**

A ranking by descriptive content ties two presentations with the same features.

Give two presentations the same face value. A ranking by that value ties them, leaving a maximal candidate unrealized. The original ranking can favor one presentation even while their descriptions agree. This retrospective analogy requires a reason to measure greatness solely by descriptive features.

[`Philosophy.Critiques.Ontological.Kant.Determination.anselm`](../Philosophy/Critiques/Ontological/Kant.lean#L246) · [Record](../Catalog/critiques/ontological/results/kant-determination-anselm.json)

<a id="kant-determination-descartes"></a>

**Descartes · Survives**

Necessary existence can distinguish candidates who are both present.

Two wise candidates exist at the second world. Only one exists at both worlds. Removing necessary existence admits the second candidate too. Keeping it, the original proof has a genuine witness. The test leaves open why necessary existence should count as a perfection and why a perfect being is possible.

[`Philosophy.Critiques.Ontological.Kant.Determination.descartes`](../Philosophy/Critiques/Ontological/Kant.lean#L297) · [Record](../Catalog/critiques/ontological/results/kant-determination-descartes.json)

<a id="kant-determination-leibniz"></a>

**Leibniz · Premise**

Counting ordinary presence as a perfection adds nothing to the test for a bearer.

Removing the existence requirement leaves every eligible bearer unchanged. A wise candidate can exist only elsewhere. For bare existence to bring it here, the original rule requires every possible individual to be present here. The conclusion still follows if the transfer rule is granted. A stronger modal reading of existence would need its own defense.

[`Philosophy.Critiques.Ontological.Kant.Determination.leibniz`](../Philosophy/Critiques/Ontological/Kant.lean#L350) · [Record](../Catalog/critiques/ontological/results/kant-determination-leibniz.json)

- [`Philosophy.Critiques.Ontological.Kant.Determination.bridge_cost`](../Philosophy/Critiques/Ontological/Kant.lean#L327)

<a id="kant-determination-scott"></a>

**Scott · full · Scope**

Dropping symmetry lets one individual have necessary existence in only one of two worlds.

A world sees itself and a second world which sees only itself. The sole individual has necessary existence only at the second. With symmetric access and unrestricted properties this split is impossible, yet Scott’s proof can still succeed. The comparison allows every property. It asks whether the individual differs across worlds. With symmetry restored, the division disappears. This is one disputed interpretation of a real predicate.

[`Philosophy.Critiques.Ontological.Kant.Determination.scott`](../Philosophy/Critiques/Ontological/Kant.lean#L385) · [Record](../Catalog/critiques/ontological/results/kant-determination-scott.json)

- [`Philosophy.Arguments.Ontological.ScottKB.diagonal`](../Philosophy/Arguments/Ontological/ScottKB.lean#L179)

<a id="kant-determination-restricted"></a>

**Scott · restricted · Scope**

Necessary existence can distinguish two present individuals even with symmetric access.

Hold the two worlds and positivity rule fixed. If an outsider has a feature unique to one world, its essence can fail to recur. Restrict properties to those fixed for each person and everyone’s essences recur. Neither range lets this feature divide Godlike bearers. The test uses recurrence of essences and leaves Kant’s criterion open.

[`Philosophy.Critiques.Ontological.Restricted.determination`](../Philosophy/Critiques/Ontological/Restricted.lean#L213) · [Record](../Catalog/critiques/ontological/results/kant-determination-restricted.json)

- [`Philosophy.Critiques.Ontological.Restricted.god_no_division`](../Philosophy/Critiques/Ontological/Restricted.lean#L198)


### Hume · An empty alternative

Cleanthes replies to Demea that a distinct conception of nonexistence defeats a demonstration. We test the strong denial that nothing answers the description.

[David Hume, Dialogues concerning Natural Religion (1779)](https://davidhume.org/texts/d/9) · Part IX, §§5–6, KS 189–190.

Cleanthes is answering Demea’s argument from necessity. His words enter the other proofs here as a test of their scope.

<a id="hume-empty-alternative-anselm"></a>

**Anselm · Scope**

Picturing an empty situation leaves Anselm II’s actual conclusion intact.

In a two-situation example the highest idea has an actual instance yet can be pictured without one. In that picture either the comparison with an imagined rival or the ranking rule fails. Anselm II does not require both rules to hold in every picture. Calling a picture distinct enough to establish possibility takes another step.

[`Philosophy.Critiques.Ontological.Hume.denial_anselm`](../Philosophy/Critiques/Ontological/Hume.lean#L72) · [Record](../Catalog/critiques/ontological/results/hume-empty-alternative-anselm.json)

- [`Philosophy.Critiques.Ontological.Hume.transfer_gap`](../Philosophy/Critiques/Ontological/Hume.lean#L56)
- [`Philosophy.Arguments.DivineExistence.Anselm.countermodel_without_absence_rank`](../Philosophy/Arguments/DivineExistence/Anselm.lean#L117)

<a id="hume-empty-alternative-descartes"></a>

**Descartes · Step fails**

One admitted situation without an instance breaks the move from clarity to a possible bearer.

A possible bearer would exist everywhere and keep the features of the idea. In the counterexample the enduring candidate lacks wisdom and the wise one can disappear. The test holds the other Cartesian premises fixed. Descartes can question whether the imagined absence represents a genuine possibility.

[`Philosophy.Critiques.Ontological.Hume.denial_descartes`](../Philosophy/Critiques/Ontological/Hume.lean#L83) · [Record](../Catalog/critiques/ontological/results/hume-empty-alternative-descartes.json)

- [`Philosophy.Arguments.DivineExistence.Fifth.countermodel_without_realization`](../Philosophy/Arguments/DivineExistence/Fifth.lean#L111)

<a id="hume-empty-alternative-leibniz"></a>

**Leibniz · Survives**

An actual bearer can coexist with an alternative lacking one.

The wise candidate lives only in the situation designated actual. Every premise holds there. Switching actuality to the other situation breaks the rule that transfers existence to actuality. The rule in this reconstruction picks out one actual situation. Requiring it to work at every situation would strengthen the proof.

[`Philosophy.Critiques.Ontological.Hume.denial_leibniz`](../Philosophy/Critiques/Ontological/Hume.lean#L96) · [Record](../Catalog/critiques/ontological/results/hume-empty-alternative-leibniz.json)

<a id="hume-empty-alternative-scott"></a>

**Scott · full · Conflict**

An accessible situation with no Godlike being conflicts with the positivity of necessary existence, given the remaining rules.

Even before asking about a missing bearer, noncontradictory positivity, closure under necessary consequence and positive necessary existence force each world to see only itself under symmetry. Drop the last premise and two linked worlds can differ over whether there is a bearer. The critic still owes a reason for taking the imagined world as accessible. The restricted reading tests a setting with genuinely distinct alternatives.

[`Philosophy.Critiques.Ontological.Hume.denial_scott`](../Philosophy/Critiques/Ontological/Hume.lean#L114) · [Record](../Catalog/critiques/ontological/results/hume-empty-alternative-scott.json)

- [`Philosophy.Arguments.Ontological.ScottKB.diagonal`](../Philosophy/Arguments/Ontological/ScottKB.lean#L179)
- [`Philosophy.Arguments.Ontological.ScottKB.Tests.omit_a5`](../Philosophy/Arguments/Ontological/ScottKB.lean#L381)

<a id="hume-empty-alternative-restricted"></a>

**Scott · restricted · Conflict**

Even without general modal collapse, an accessible world with no Godlike bearer conflicts with Scott’s fifth axiom.

Given the other restricted postulates and symmetric access, that axiom is equivalent to ruling out every such gap. Without it, predicates can distinguish two worlds while treating everyone alike within each. Only one world then has bearers. The critic still owes a reason to count the imagined gap as accessible. Restricting predicates alone supplies none.

[`Philosophy.Critiques.Ontological.Restricted.denial`](../Philosophy/Critiques/Ontological/Restricted.lean#L231) · [Record](../Catalog/critiques/ontological/results/hume-empty-alternative-restricted.json)

- [`Philosophy.Critiques.Ontological.Restricted.empty_world`](../Philosophy/Critiques/Ontological/Restricted.lean#L248)


### Hume · One loss at a time

Cleanthes asks why conceivable changes to particles should count against matter if similar changes can be imagined for deity. We use his comparison to test the scope of the denial.

[David Hume, Dialogues concerning Natural Religion (1779)](https://davidhume.org/texts/d/9) · Part IX, §7, KS 190, read with §§5–6.

This comparison extends Cleanthes’s example of particles. We vary the individual that fails to qualify.

<a id="hume-separate-loss-anselm"></a>

**Anselm · Survives**

Every individual can drop out while the maximal idea always has an instance.

One individual fills the role in the first imagined situation and a different one in the second. Anselm II still gives an actual instance. Even the stronger comparison in III holds. The idea stays the same. Identity of its instances across pictures is an extra demand.

[`Philosophy.Critiques.Ontological.Hume.separate_anselm`](../Philosophy/Critiques/Ontological/Hume.lean#L130) · [Record](../Catalog/critiques/ontological/results/hume-separate-loss-anselm.json)

<a id="hume-separate-loss-descartes"></a>

**Descartes · Conflict**

The Cartesian premises secure one enduring individual.

Necessary existence as a perfection keeps a possible bearer in existence. The separate premise about essential features keeps that individual qualified. Dropping the latter lets wisdom change while everyone survives. A loss of wisdom and the disappearance of the individual are different objections.

[`Philosophy.Critiques.Ontological.Hume.separate_descartes`](../Philosophy/Critiques/Ontological/Hume.lean#L147) · [Record](../Catalog/critiques/ontological/results/hume-separate-loss-descartes.json)

<a id="hume-separate-loss-leibniz"></a>

**Leibniz · Survives**

Every situation can have a perfect bearer even though each candidate can disappear.

Two wise candidates are present here. Each other situation retains just one of them. Both transfer back to actuality, and the third, ignorant candidate never qualifies. Adding uniqueness here changes the answer. If every situation is occupied, each bearer must then be the same actual one.

[`Philosophy.Critiques.Ontological.Hume.separate_leibniz`](../Philosophy/Critiques/Ontological/Hume.lean#L216) · [Record](../Catalog/critiques/ontological/results/hume-separate-loss-leibniz.json)

- [`Philosophy.Critiques.Ontological.Hume.fixed_of_unique`](../Philosophy/Critiques/Ontological/Hume.lean#L203)

<a id="hume-separate-loss-scott"></a>

**Scott · full · Scope**

Different isolated worlds may select different individuals. No accessible change of bearer remains.

With every property available, the negation and closure rules A1a and A2, positive necessary existence A5 and symmetry force each world to see only itself. Two disconnected worlds can still choose different individuals. The domain is fixed. This tests loss of Godlikeness. It does not model annihilation of an individual.

[`Philosophy.Critiques.Ontological.Hume.separate_scott`](../Philosophy/Critiques/Ontological/Hume.lean#L251) · [Record](../Catalog/critiques/ontological/results/hume-separate-loss-scott.json)

- [`Philosophy.Arguments.Ontological.ScottKB.diagonal`](../Philosophy/Arguments/Ontological/ScottKB.lean#L179)
- [`Philosophy.Arguments.Ontological.ScottKB.two_world_model`](../Philosophy/Arguments/Ontological/ScottKB.lean#L262)

<a id="hume-separate-loss-restricted"></a>

**Scott · restricted · Survives**

Each candidate can lose Godlikeness across an accessible step while every world has exactly one bearer.

The two worlds see each other. Admitted properties are unchanged when we swap both people and worlds together. The first person qualifies in one world and the second in the other. This concerns a role in a fixed population. Allowing every property of a named person to be recast as a condition on everyone would force the same bearer to persist.

[`Philosophy.Critiques.Ontological.Restricted.separate_loss`](../Philosophy/Critiques/Ontological/Restricted.lean#L279) · [Record](../Catalog/critiques/ontological/results/hume-separate-loss-restricted.json)

- [`Philosophy.Critiques.Ontological.Restricted.fixed_parameter`](../Philosophy/Critiques/Ontological/Restricted.lean#L293)

## Bulgakov’s Tragedy of Philosophy

[Begin with the three original arguments](Bulgakov.md). These rows are three stages of our reading. Bulgakov criticizes philosophical systems, while the tests concern particular inferences about opposition, reference and love. The central test asks whether one rule can recover an answer from the proposed starting information in every case. A counterexample needs two admissible cases with the same input and different answers. Which cases to admit remains a philosophical issue.

| Reading | Fichte | Hegel | Spinoza |
| --- | --- | --- | --- |
| Bulgakov · First principle | [Step fails](#bulgakov-bare-start-fichte) | [Step fails](#bulgakov-bare-start-hegel) | [Step fails](#bulgakov-bare-start-spinoza) |
| Bulgakov · Restoring the relation | [Survives](#bulgakov-add-relation-fichte) | [Survives](#bulgakov-add-relation-hegel) | [Survives](#bulgakov-add-relation-spinoza) |
| Bulgakov · A stronger demand | [Premise](#bulgakov-limit-fichte) | [Scope](#bulgakov-limit-hegel) | [Conflict](#bulgakov-limit-spinoza) |

### Bulgakov · First principle

Bulgakov reads judgment through a subject, its nature and their actual union. Can one of these tell us the others?

[Sergij Bulgakov, The Tragedy of Philosophy](https://predanie.clients-cdnnow.ru/uploads/ftp/bulgakov-sergey-niko/sochineniya-v-dvuh-tomah/bulgakov-s-n-sochinenia-v-dvukh-tomakh-tom-1-filosofia-khozyaystva-tragedia-filosofii-1993.pdf#page=324) · I.1–2, Russian text in Сочинения I (Nauka, 1993), pp. 325–326, 329.

Do two possible cases agree about what we start with and disagree about what we hope to derive?

<a id="bulgakov-bare-start-fichte"></a>

**Fichte · Step fails**

Self-positing alone leaves the act of opposition open.

Hold the I’s position fixed. One argument stops there. A second introduces opposition and so has a term opposed to the I. These are stages of an argument. Fichte himself treats the form of opposition as independent.

[`Philosophy.Critiques.Bulgakov.Fichte.self_alone`](../Philosophy/Critiques/Bulgakov/Fichte.lean#L40) · [Record](../Catalog/critiques/bulgakov/results/self-alone.json)

<a id="bulgakov-bare-start-hegel"></a>

**Hegel · Step fails**

Knowing the claim and the turn leaves the speaker unidentified.

Exchange the two speakers while keeping the words and the order fixed. Every utterance changes speaker. A rule using only the report must give the same answer. The test concerns what the report reveals. Hegel’s argument about immediate certainty already allows several speakers.

[`Philosophy.Critiques.Bulgakov.Hegel.shared_predicates`](../Philosophy/Critiques/Bulgakov/Hegel.lean#L44) · [Record](../Catalog/critiques/bulgakov/results/shared-predicates.json)

- [`Philosophy.Critiques.Bulgakov.Hegel.rival_reports`](../Philosophy/Critiques/Bulgakov/Hegel.lean#L96)
- [`Philosophy.Critiques.Bulgakov.Hegel.changed_evidence`](../Philosophy/Critiques/Bulgakov/Hegel.lean#L108)

<a id="bulgakov-bare-start-spinoza"></a>

**Spinoza · Step fails**

Knowing that there is a lover leaves open whose activity we are describing.

Both the whole and the human expression are acts of intellectual love. Knowing that each has a bearer leaves open which level of the activity we are describing. This tests the thin starting point Bulgakov calls the copula. Spinoza also attributes thought to substance.

[`Philosophy.Critiques.Bulgakov.Spinoza.bare_being`](../Philosophy/Critiques/Bulgakov/Spinoza.lean#L63) · [Record](../Catalog/critiques/bulgakov/results/bare-being.json)

- [`Philosophy.Critiques.Bulgakov.Spinoza.claims_reading`](../Philosophy/Critiques/Bulgakov/Spinoza.lean#L133)


### Bulgakov · Restoring the relation

Restore a distinction each philosopher makes and ask what the richer account can actually explain.

[Sergij Bulgakov, The Tragedy of Philosophy](https://predanie.clients-cdnnow.ru/uploads/ftp/bulgakov-sergey-niko/sochineniya-v-dvuh-tomah/bulgakov-s-n-sochinenia-v-dvukh-tomakh-tom-1-filosofia-khozyaystva-tragedia-filosofii-1993.pdf#page=349) · I.2.A–C, Russian edition, pp. 350–353, 359–362, 375–376. See also Excursus III, pp. 503–506..

Give the philosopher the extra resources the text actually provides. Which claim can now be recovered?

<a id="bulgakov-add-relation-fichte"></a>

**Fichte · Survives**

With the further act given, the formal opposite is determined.

Name either side of a two-sided contrast as the I’s place. Opposition selects the other side. Knowing only that opposition occurred leaves open which side it selected. This is Fichte’s narrower claim about the form of opposition. It gives no particular object of experience.

[`Philosophy.Critiques.Bulgakov.Fichte.opposition_rule`](../Philosophy/Critiques/Bulgakov/Fichte.lean#L45) · [Record](../Catalog/critiques/bulgakov/results/opposition-rule.json)

<a id="bulgakov-add-relation-hegel"></a>

**Hegel · Survives**

When the tree claim always comes first, the words tell us the turn.

Two people each speak once. Given who opened, the tree claim identifies the opener and the house claim identifies the other speaker. Allow the same words on either turn and this rule fails. The model presupposes two people. Identifying a speaker leaves the origin of self-consciousness open.

[`Philosophy.Critiques.Bulgakov.Hegel.fixed_order`](../Philosophy/Critiques/Bulgakov/Hegel.lean#L68) · [Record](../Catalog/critiques/bulgakov/results/fixed-order.json)

- [`Philosophy.Critiques.Bulgakov.Hegel.situated_speech`](../Philosophy/Critiques/Bulgakov/Hegel.lean#L57)

<a id="bulgakov-add-relation-spinoza"></a>

**Spinoza · Survives**

One act can belong to the human mind and to God through that mind.

The model gives the human act both attributions. The human mind is personal, God is impersonal and the divine activity is intellectual love. No divine passion is needed. Spinoza supplies the qualification in Vp36. A mere part relation does not specify how to attribute an act.

[`Philosophy.Critiques.Bulgakov.Spinoza.qualified_attribution`](../Philosophy/Critiques/Bulgakov/Spinoza.lean#L191) · [Record](../Catalog/critiques/bulgakov/results/qualified-attribution.json)

- [`Philosophy.Critiques.Bulgakov.Spinoza.participation`](../Philosophy/Critiques/Bulgakov/Spinoza.lean#L143)


### Bulgakov · A stronger demand

Bulgakov asks whether we have reached a concrete world or a living subject. Test the extra assumption that would justify the stronger answer.

[Sergij Bulgakov, The Tragedy of Philosophy](https://predanie.clients-cdnnow.ru/uploads/ftp/bulgakov-sergey-niko/sochineniya-v-dvuh-tomah/bulgakov-s-n-sochinenia-v-dvukh-tomakh-tom-1-filosofia-khozyaystva-tragedia-filosofii-1993.pdf#page=507) · Excursus III, pp. 510–514, 517–518 and I.2.B–C, pp. 359–362, 375–376, Russian edition.

Which commitment would have to come from the critic?

<a id="bulgakov-limit-fichte"></a>

**Fichte · Premise**

How resistance feels can distinguish an insect from grass under a further assumption.

Hold opposition and stillness fixed. Suppose grass feels soft and smooth, and each insect feels hard or rough. Neither feature alone suffices. The pair works until we admit a soft, smooth insect. Fichte discusses felt hardness and roughness. Bulgakov supplies grass and the insect. The proposed correlation is our test.

[`Philosophy.Critiques.Bulgakov.Fichte.felt_resistance`](../Philosophy/Critiques/Bulgakov/Fichte.lean#L113) · [Record](../Catalog/critiques/bulgakov/results/felt-resistance.json)

- [`Philosophy.Critiques.Bulgakov.Fichte.check_and_content`](../Philosophy/Critiques/Bulgakov/Fichte.lean#L80)

<a id="bulgakov-limit-hegel"></a>

**Hegel · Scope**

The objection applies exactly when the available traits leave the two people alike.

Either person may open. Any description that singles each out gives a rule for identification. Both can be speakers, yet only one may occupy a reserved seat. Hegel explicitly includes individuality in the Concept. Identifying a person by a distinguishing trait still presupposes someone to identify.

[`Philosophy.Critiques.Bulgakov.Hegel.individuation`](../Philosophy/Critiques/Bulgakov/Hegel.lean#L117) · [Record](../Catalog/critiques/bulgakov/results/individuation.json)

- [`Philosophy.Critiques.Bulgakov.Hegel.richer_profile`](../Philosophy/Critiques/Bulgakov/Hegel.lean#L128)

<a id="bulgakov-limit-spinoza"></a>

**Spinoza · Conflict**

Passing personality from the human expression to the whole already commits us to divine personality.

Grant a personal human mind and only two bearer roles. Transfer, a personal bearer for every intellectual love and divine personality each imply the other two. Denying divine personality then clashes with either rule. The transfer rule gives no independent reason to accept Bulgakov’s conclusion here. The converse relies on both the two roles and the personal human mind.

[`Philosophy.Critiques.Bulgakov.Spinoza.personality_equivalences`](../Philosophy/Critiques/Bulgakov/Spinoza.lean#L104) · [Record](../Catalog/critiques/bulgakov/results/personality-equivalences.json)

- [`Philosophy.Critiques.Bulgakov.Spinoza.personal_bridge`](../Philosophy/Critiques/Bulgakov/Spinoza.lean#L209)
- [`Philosophy.Critiques.Bulgakov.Spinoza.finite_love_only`](../Philosophy/Critiques/Bulgakov/Spinoza.lean#L223)

## The Monday announcement

[Elga and Lewis](SleepingBeauty.md) both use the probability of Heads conditional on Monday calculated on waking as the probability of Heads **after** the announcement. [Pust](https://udel.edu/~jpust/Conditionalization%20and%20Essentially%20Indexical%20Credence.pdf#page=35) challenges the justification for the substitution. The arithmetic credit goes to [Dorr](https://www.forum2.org/mellon/lj/beauty_dorr.pdf). The same-answer test is our alternative, informed by [Titelbaum’s model SB1](https://philosophersannual.org/pa28articles/titelbaum.pdf#page=29). It leaves the question of which updates are rational open.

| Reading | Elga | Lewis |
| --- | --- | --- |
| Pust · Same thought | [Step fails](#beauty-identity-elga) | [Step fails](#beauty-identity-lewis) |
| Reply to Pust · Same answers | [Premise](#beauty-proxy-elga) | [Premise](#beauty-proxy-lewis) |
| Pust · The later half | [Survives](#beauty-fair-elga) | [Conflict](#beauty-fair-lewis) |

### Pust · Same thought

The thought that it is Monday now may depend on the moment when Beauty thinks it. Pust asks whether her earlier beliefs covered that later thought.

[Joel Pust, Conditionalization and Essentially Indexical Credence (2012)](https://udel.edu/~jpust/Conditionalization%20and%20Essentially%20Indexical%20Credence.pdf#page=9) · §I, p. 299 n. 12 and pp. 310–311. Author’s manuscript pp. 9 and 35–36..

Does a correct number show that the earlier belief covered what Beauty later learned?

<a id="beauty-identity-elga"></a>

**Elga · Step fails**

The calculation still gives one third. Direct conditioning on the later thought fails.

With three equal weights, Monday Heads accounts for half of Monday. Beauty can use that earlier question, but the new thought has no entry at waking. We grant the equation to isolate the missing reason for it. This leaves the numerical answer open.

[`Philosophy.Critiques.Beauty.elga_identity`](../Philosophy/Critiques/Beauty.lean#L35) · [Record](../Catalog/critiques/beauty/results/elga-identity.json)

- [`Philosophy.Epistemology.SleepingBeauty.Pust.indexical_barrier`](../Philosophy/Epistemology/SleepingBeauty/Pust.lean#L118)
- [`Philosophy.Epistemology.SleepingBeauty.Elga.monday_balance`](../Philosophy/Epistemology/SleepingBeauty/Elga.lean#L111)

<a id="beauty-identity-lewis"></a>

**Lewis · Step fails**

The earlier conditional is two thirds. Its use as the later belief needs another reason.

With weights of two, one and one, two of the three Monday units favor Heads. The later thought is absent even if Beauty gives exactly that answer. The argument for one half on waking does not depend on the announcement.

[`Philosophy.Critiques.Beauty.lewis_identity`](../Philosophy/Critiques/Beauty.lean#L46) · [Record](../Catalog/critiques/beauty/results/lewis-identity.json)

- [`Philosophy.Epistemology.SleepingBeauty.Lewis.retains`](../Philosophy/Epistemology/SleepingBeauty/Lewis.lean#L31)
- [`Philosophy.Epistemology.SleepingBeauty.Pust.coincidence`](../Philosophy/Epistemology/SleepingBeauty/Pust.lean#L173)


### Reply to Pust · Same answers

Suppose the day stays fixed through the interview. Our rival reading allows the earlier Monday question to stand in for the later one if their answers agree in every possibility.

[Joel Pust, Conditionalization and Essentially Indexical Credence (2012)](https://udel.edu/~jpust/Conditionalization%20and%20Essentially%20Indexical%20Credence.pdf#page=9) · Pust, p. 299 n. 12, manuscript p. 9, challenging Titelbaum’s Model SB1, p. 583. The proxy and changed date are our tests..

What does the extra rule recover, and when would it fail?

<a id="beauty-proxy-elga"></a>

**Elga · Premise**

The proxy recovers a waking third from the later half.

With equal Tails weights and a later half, the proxy works exactly when the two questions always agree and the waking answer is one third. A changed date breaks that agreement. The equal split matters. Weights of one, one and two keep the Monday half but yield a waking quarter.

[`Philosophy.Critiques.Beauty.elga_proxy`](../Philosophy/Critiques/Beauty.lean#L85) · [Record](../Catalog/critiques/beauty/results/elga-proxy.json)

- [`Philosophy.Critiques.Beauty.substitute_iff`](../Philosophy/Critiques/Beauty.lean#L64)
- [`Philosophy.Epistemology.SleepingBeauty.Elga.without_symmetry`](../Philosophy/Epistemology/SleepingBeauty/Elga.lean#L136)

<a id="beauty-proxy-lewis"></a>

**Lewis · Premise**

The proxy recovers the rise from one half to two thirds.

With Lewis’s waking premises and equal Tails weights, the proxy works exactly when the questions always agree and the later answer is two thirds. Permission to substitute is disputed. Even a later answer of two thirds cannot repair a change in the answers about the date.

[`Philosophy.Critiques.Beauty.lewis_proxy`](../Philosophy/Critiques/Beauty.lean#L103) · [Record](../Catalog/critiques/beauty/results/lewis-proxy.json)

- [`Philosophy.Critiques.Beauty.substitute_iff`](../Philosophy/Critiques/Beauty.lean#L64)
- [`Philosophy.Epistemology.SleepingBeauty.Pust.same_day`](../Philosophy/Epistemology/SleepingBeauty/Pust.lean#L155)


### Pust · The later half

Keep the toss fair and still to come. Try a later credence of one half, then ask which waking beliefs can coexist with the shared equation.

[Joel Pust, Conditionalization and Essentially Indexical Credence (2012)](https://udel.edu/~jpust/Conditionalization%20and%20Essentially%20Indexical%20Credence.pdf#page=6) · §I, pp. 297–299, (1)–(5) and n. 8, §VII, p. 315 n. 45. Manuscript pp. 6–9 and 36–37 n. 39..

Does keeping the later half force a single waking answer?

<a id="beauty-fair-elga"></a>

**Elga · Survives**

A later half fits Elga’s third. Without the equation it also fits a waking half.

Compare weights of one, one, one with two, one, one for Monday Heads, Monday Tails and Tuesday Tails. The same Tails split and later half fit both. Only the first obeys the equation. These examples establish compatibility. They leave open which way of learning the day is rational.

[`Philosophy.Critiques.Beauty.elga_fair`](../Philosophy/Critiques/Beauty.lean#L118) · [Record](../Catalog/critiques/beauty/results/elga-fair.json)

- [`Philosophy.Epistemology.SleepingBeauty.Elga.tails_indifference`](../Philosophy/Epistemology/SleepingBeauty/Elga.lean#L95)
- [`Philosophy.Epistemology.SleepingBeauty.Pust.three_policies`](../Philosophy/Epistemology/SleepingBeauty/Pust.lean#L60)

<a id="beauty-fair-lewis"></a>

**Lewis · Conflict**

Two halves conflict with the equation. Lewis keeps the equation and gives up the later half.

Keep his waking half and equal Tails weights. The Monday conditional remains two thirds. Choosing that as the later answer restores the equation. A later half rules it out. The conflict itself requires no equal Tails split. It can disappear in a different experiment that allows Tuesday Heads.

[`Philosophy.Critiques.Beauty.lewis_fair`](../Philosophy/Critiques/Beauty.lean#L145) · [Record](../Catalog/critiques/beauty/results/lewis-fair.json)

- [`Philosophy.Epistemology.SleepingBeauty.Pust.two_halves_require_revision`](../Philosophy/Epistemology/SleepingBeauty/Pust.lean#L34)
- [`Philosophy.Epistemology.SleepingBeauty.Pust.keep_prior`](../Philosophy/Epistemology/SleepingBeauty/Pust.lean#L48)
- [`Philosophy.Epistemology.SleepingBeauty.Pust.heads_on_tuesday`](../Philosophy/Epistemology/SleepingBeauty/Pust.lean#L77)

## What changed in the readings?

The procedure follows [Fuenmayor and Benzmüller, §§3.1–3.4](https://arxiv.org/abs/1906.06582). Read the objection against a sympathetic version of its target. Make the interpretation of each term explicit. Look for a positive model, a nearby failure and a rival explanation of the failure. Then return to the source and retest the changed premise. The cases below give a sample of these revisions.

- **Gaunilo.** Requiring a better land just when the best is absent assumes the very outcome at issue under the comparison rules. A stronger preservation rule also constrains a lesser land. The two new models vary that rule while agreeing about which lands exist.
- **Kant.** An empty definition can leave an inference intact when there is independent evidence of possibility. The [Leibniz comparison](Perfections.md) supplies just such a premise, then asks whether the test for compatibility already assumes the hard part. An equivalence reveals a burden of justification. It does not by itself show a circular historical argument.
- **Hume.** Everyone can fail somewhere while someone always qualifies. Under full properties Scott’s premises and symmetry leave no distinct accessible world. Restricting the range permits the swap across a genuine alternative. Closing the range under individual parameters changes the result again.
- **Bulgakov.** Mutual dependence can coexist with exact recovery. We try the target’s own resources next. In a fixed dialogue words may already identify the turn. A human expression of divine activity can support a qualified attribution. Requiring unqualified divine personality is a stronger test.
- **Pust.** Insist on exactly the same time-specific thought and the earlier credence function lacks an entry. Permit a substitute that agrees at every alternative, and the result now depends on the date remaining unchanged. Neither test fixes the Sunday prior.

These are Lean consequences of particular formalizations. OpenAI Codex assisted with the research, reconstruction and tests. Historical adequacy and independent human review remain open.
