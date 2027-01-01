[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Choice.lean) · [Client tests](../../Tests/StudyChoice.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-preference.json)

# Preference logic and comparisons of outcome sets

**How can a preference between individual outcomes be extended to plans with several possible outcomes?**

Use a strict better-than relation. The all-pairs rule requires every outcome of the first plan to beat every rival outcome. The coverage rule lets each rival outcome have its own better match. Halpern’s rule also requires a nonempty first plan and matches unbeaten by any rival.

## Does a plan yielding 1 or 5 points beat a plan yielding 3 for sure?

Coverage says yes because 5 beats 3. The all-pairs test fails because 1 loses to 3. The steady plan also fails to cover the variable one because 3 cannot beat 5.

[`Preference.variable_score`](../../Philosophy/Logic/Studies/Choice.lean#L139) · [Record](../../Catalog/logics/studies/results/logic-preference-preference-variable-score.json)

## Must a single premium ticket beat every standard ticket if premium beats standard on each of two tracks?

No. Tickets from different tracks are incomparable. Each standard ticket has its own unbeaten upgrade, so even Halpern’s rule holds without one ticket beating both.

[`Preference.two_tracks`](../../Philosophy/Logic/Studies/Choice.lean#L172) · [Record](../../Catalog/logics/studies/results/logic-preference-preference-two-tracks.json)

## Can an unbounded set of scores beat itself?

Coverage says yes because every natural number has a larger successor. Halpern’s rule blocks self-comparison because every proposed witness can itself be beaten.

[`Preference.endless_improvement`](../../Philosophy/Logic/Studies/Choice.lean#L191) · [Record](../../Catalog/logics/studies/results/logic-preference-preference-endless-improvement.json)

## Scope

The direction follows the opening quantified formulas of §3.3. The later modal paraphrase there exchanges the roles of the two sets. These tests concern strict comparisons without probabilities, expected utility or changes of preference.

## Sources and credit

- [SEP · Preference Logic](https://plato.stanford.edu/entries/logic-preference/#PreLif), §3.3, Preference lifting, first displayed formulas and the account of Halpern’s relation. Fenrong Liu and Leon van der Torre set out alternatives for lifting comparisons between worlds to comparisons between sets.
- [Defining Relative Likelihood in Partially-Ordered Preferential Structures](https://www.cs.cmu.edu/afs/cs/project/jair/pub/volume7/halpern97a.pdf), §2, Example 2.2 and Definition 2.3, p. 5. The infinite ascending example and the requirement that a better witness dominate the rival set come from Halpern’s treatment of relative likelihood.

## Compare

[Deontic logic and contrary-to-duty obligations](logic-deontic.md) · [Mally’s deontic logic](mally-deontic.md)
