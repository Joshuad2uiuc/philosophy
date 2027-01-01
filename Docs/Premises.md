# What does each premise contribute?

If a proof of “the fish feel joy” starts by assuming “the fish swim at ease,” check how the model defines both expressions. Different words can conceal the same condition. Conversely, a premise that disappears from a calculation may be what makes the case possible.

## Run the check

In a [trusted checkout](GettingStarted.md#check-a-contribution), build the library and the [worked tests](../Tests/Premises.lean), then read the report. Rerun the first command after changing any Lean file. The second reads the last compiled inventory.

```sh
./Tools/check.sh
python3 Tools/catalog.py --premises
```

The [Lean inventory](../Tools/Inventory.lean) examines each public theorem once, excluding generated lemmas. The report distinguishes theorems with catalog results from other supporting theorems. It numbers proof hypotheses from one, including unnamed arrows. Data parameters such as an agent or a time do not count. It asks two questions.

* **Does a hypothesis repeat the conclusion?** Lean can treat the propositions as identical by computation and unfolding definitions. The hypothesis alone suffices.
* **Is a hypothesis absent from the proof term?** After applying the proof to its parameters and reducing the outer function applications, the tool looks for that variable. Its type may still be essential to state the theorem.

The check is advisory. A proof may mention an unnecessary assumption, several premises together may encode the conclusion, or the premises may be inconsistent. A quiet report settles none of those questions. The tests below change a condition or construct a witness to see what happens. They concern the models and leave the historical readings open to review.

## The restricted Cogito

“Every existing thinker exists” has two hypotheses. The [restricted premise](../Philosophy/Arguments/Cogito/Descartes.lean#L101) returns the first, existence, without using the second, thinking. This is an intentional illustration of the restriction.

In [`restricted_is_insufficient`](../Tests/Premises.lean#L27) the scene contains a thought attributed to Ada. Choose an empty domain of existing subjects. The restricted principle still holds, yet the domain fails to include the thinker. The [unrestricted inference](../Philosophy/Arguments/Cogito/Descartes.lean#L91) requires a reason to admit the subject.

## The happiness of fish

In [`actual`](../Philosophy/Arguments/HappinessOfFish.lean#L27), the very same test for play sets both ease and felt joy. Although [`returned`](../Philosophy/Arguments/HappinessOfFish.lean#L76) takes a route through analogy, [`fixed_case`](../Tests/Premises.lean#L77) shows that its hypothesis and conclusion coincide by definition.

The [pool model](../Philosophy/Arguments/HappinessOfFish.lean#L84-L92) lets felt joy vary independently. The observer can distinguish play from flight and bait without distinguishing a joyful fish from a joyless one at play. The [law](../Philosophy/Arguments/HappinessOfFish/Comparison.lean#L36) says that every fish at ease and secure feels joy.

[`bridge_in_pool`](../Tests/Premises.lean#L83) checks the precise result. **Given knowledge of ease, knowing joy is equivalent to knowing the law in this pool.** The pool keeps the fish secure and places the same fish at every position. That is why learning about the one fish can also settle the general law here. [`watch_does_not_supply_law`](../Tests/Premises.lean#L89) shows the observations alone leave it open.

## Two bounds that make a case possible

* **Transfers.** The price comparison in [`loss_window`](../Philosophy/Arguments/Chamberlain/Readings.lean#L211) omits `k ≤ n`. But can the second ledger actually be reached from the first by transfers? [`feasible_season`](../Tests/Premises.lean#L101) proves this happens exactly when `k ≤ n`.
* **Testimony.** [`some_loss`](../Philosophy/Arguments/TestimonialInjustice/Readings.lean#L449) quantifies over lists matching the data. [`realizable_rate`](../Tests/Premises.lean#L134) proves that such a list exists exactly when the count of restored reports fits within the list length. With one restoration and no entries, [`impossible_rate`](../Tests/Premises.lean#L140) proves both the universal loss claim and the absence of any matching list.

## A classification and a construction

* **Is and ought.** [`limited_general`](../Philosophy/Arguments/IsOught/Reconstruction.lean#L56) retains the classification `Breakable` from the reading. [`no_classification_needed`](../Tests/Premises.lean#L114) derives the same conclusion without it. In [`unbreakable_case`](../Tests/Premises.lean#L119) the remaining assumptions hold even though `Breakable` fails.
* **Clark on grounds.** [`grounds_iff`](../Philosophy/Epistemology/Knowledge/Clark.lean#L60) takes evidence that one claim entails the next to construct a deduction. Its test of the earlier grounds uses only the preceding claims. [`same_grounds`](../Tests/Premises.lean#L153) changes the final inference to another admissible one and proves that the test gives the same answer.

## Two ways to restrict the subject

* **Moore.** In [`readily_silent`](../Philosophy/Arguments/ExternalWorld/Reconstruction.lean#L148), a world without experiences still contains the objects. Must those objects be hands? [`silence_without_hands`](../Tests/Premises.lean#L44) changes just that classification. The two silence conditions still hold, and the scene no longer contains two hands.
* **Scott.** [`flawlessness_at`](../Philosophy/Arguments/Ontological/ScottKB.lean#L747) and [`monotheism_at`](../Philosophy/Arguments/Ontological/ScottKB.lean#L751) restrict the claims to individuals in a world's domain. Their [underlying proofs](../Philosophy/Arguments/Ontological/ScottKB.lean#L99-L116) work for any candidates. Does that put a Godlike candidate in the local domain? In [`candidate_outside_domain`](../Tests/Premises.lean#L59) the domain contains one individual, while another satisfies all the positive properties. Axiom A1b holds but no local individual is Godlike. This tests A1b alone. The [full theory](../Philosophy/Arguments/Ontological/ScottKB.lean#L688-L695) has further premises.

When [reviewing a contribution](Reviewing.md), record which role the premise serves. A premise can mark the reading being studied, supply a witness, allow the statement to be formed or carry the inference itself.
