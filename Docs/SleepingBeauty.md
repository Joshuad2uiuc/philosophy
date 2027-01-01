# Sleeping Beauty and the Monday announcement

[Try Pust’s objection and the replies against both proofs](Comparisons.md#the-monday-announcement).

**How confident should Beauty be in Heads when she wakes?** She knows the plan on Sunday. Researchers will wake her on Monday, tell her the day a little later, then put her back to sleep. A fair coin decides whether to wake her again. Only Tails brings a Tuesday awakening, with no memory of Monday.

[Adam Elga, §2, author’s PDF pp. 2–4](https://swh.princeton.edu/~adame/papers/sleeping/sleeping.pdf#page=2) asks what Beauty would believe if told the day. [David Lewis, §§1–2, pp. 171–173](https://joelvelasco.net/teaching/3865/lewis%20-%20sleeping%20beauty%20reply%20to%20elga.pdf) includes that announcement in the experiment. We place the toss after Monday’s interview. Both expect the waking answer to survive a change in toss timing. We leave this open.

## The substitution

At the start of the Monday interview Beauty cannot tell which awakening this is. Write `h, m, t` for her weights on Monday Heads, Monday Tails and Tuesday Tails. She can calculate two probabilities right then.

- Her waking credence in Heads is `P(H) = h / (h + m + t)`.
- Her conditional credence given Monday is `P(H ∣ Monday) = h / (h + m)`.

**Elga and Lewis substitute that second number for her later credence `P⁺(H)` after the announcement.** Compare the last two columns.

| Reading | Weights `h, m, t` | On waking | Conditional on Monday | After the announcement |
| --- | --- | --- | --- | --- |
| Elga | 1, 1, 1 | 1/3 | 1/2 | 1/2 |
| Lewis | 2, 1, 1 | 1/2 | 2/3 | 2/3 |
| Two halves, allowed by Pust’s objection | 2, 1, 1 | 1/2 | 2/3 | 1/2 |

## Following the proofs

The declarations below belong to `Philosophy.Epistemology.SleepingBeauty`. [Elga.lean](../Philosophy/Epistemology/SleepingBeauty/Elga.lean) imports Lean’s `Init`. Its `Table` uses nonnegative integer weights to compare rational credences exactly. A fourth cell for Tuesday Heads lets us change the experiment. `Protocol` sets that weight to zero and gives both days positive weight. `Update` states the substitution.

**Elga works backward.** Because the toss is fair and still ahead, Elga assigns Heads a probability of one half after the announcement. With `Update`, `Elga.monday_balance` turns that judgment into `h = m`. If told Tails instead, Beauty should be indifferent between the two indistinguishable moments in that same history. Conditioning on Tails then gives `m = t`. Together these equalities yield `Elga.one_third`. In `Elga.without_symmetry`, weights `1, 1, 2` preserve the later half yet yield a quarter on waking.

**Lewis works forward.** [Lewis.lean](../Philosophy/Epistemology/SleepingBeauty/Lewis.lean) imports Elga’s definitions and reuses `Elga.restriction`. Both authors grant a half on Sunday and no new relevant evidence about which world is actual. Lewis adds that a change requires relevant news and that merely finding herself at an experimental awakening supplies none. So she keeps her Sunday half. Keeping `m = t` gives `h = m + t = 2m`. The substitution gives two thirds in `Lewis.half_then_two_thirds`. [Lewis, §§3–5, pp. 173–175](https://joelvelasco.net/teaching/3865/lewis%20-%20sleeping%20beauty%20reply%20to%20elga.pdf#page=3) argues that the later news about Beauty’s temporal location can defeat the appeal to known chance. `Lewis.shared_gain` applies the two arguments to separate tables. Both predict an increase of one sixth.

**Joel Pust questions the substitution itself.** [Cian Dorr, pp. 292–293](https://www.forum2.org/mellon/lj/beauty_dorr.pdf) and [Pust, pp. 298–299, (1)–(5) and n. 8](https://philpapers.org/archive/PUSCAE.pdf#page=4) agree that keeping both halves conflicts with the update equation. Dorr accepts that equation. Pust challenges its justification.

[Pust.lean](../Philosophy/Epistemology/SleepingBeauty/Pust.lean) imports Lewis. Using `Lewis.rise_iff`, the proof shows why a half on waking must rise under the update. Dropping Tuesday removes positive weight entirely from Tails. So `Pust.two_halves_require_revision` needs no equal split between Tails awakenings. Allowing Tuesday Heads or giving Tuesday zero weight can reconcile both halves with the equation. In the latter case, conditioning on Tuesday is undefined.

`Pust.keep_prior` shows how much of Lewis survives. Apply Lewis’s proof with the Monday restriction itself as the later distribution. This establishes that the earlier conditional is two thirds. Now retain that conditional and assign one half after the announcement. `Pust.three_policies` exhibits all three rows above. The last two share the very same waking weights.

## Does the later question exist at waking?

Consider the thought that it is Monday **now**. [Pust, pp. 299 n. 12, 310–315](https://philpapers.org/archive/PUSCAE.pdf#page=5) argues that the object of belief can change even while the sentence stays true. On his account the later object was unavailable to Beauty’s earlier credence function. Assigning it zero would already presuppose its availability. She can still calculate a conditional using the earlier Monday event.

In `Pust.indexical_barrier`, the definition builds in this dependence on the moment. `Pust.coincidence` shows that the numbers can still agree exactly as Lewis proposes. A rival reconstruction allows an earlier question with the same answers in every alternative to stand in for the later one. The date stays fixed within one interview. `Pust.same_day` separates the two tests and `Pust.proxy_iff` recovers the update equation on this rival reading.

[Pust’s Doppelganger case, pp. 312–313](https://philpapers.org/archive/PUSCAE.pdf#page=18) replaces Tuesday’s awakening with a duplicate who wakes on Monday after Tails. Learning that one is the original Beauty can concern the same person throughout. `Pust.personal_iff` makes the earlier restriction available on that reading. Here the toss lies in the past.

[Pust’s published conclusion, p. 315 n. 45](https://philpapers.org/archive/PUSCAE.pdf#page=21) and [his manuscript, pp. 36–37 n. 39](https://udel.edu/~jpust/Conditionalization%20and%20Essentially%20Indexical%20Credence.pdf#page=36) explain why answering these arguments falls short of a complete defense of two halves. The proofs leave open which evidence bears on the coin and how to identify the objects of belief across time.

[Catalog records](../Catalog/epistemology/sleeping-beauty/) link readings to theorems. The cited passages were consulted directly, including Dorr’s proof. OpenAI Codex assisted with the reconstruction, source comparison, Lean proofs and review. Independent human review remains open.
