[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Games.lean) · [Client tests](../../Tests/StudyGames.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-power-games.json)

# Coalition power in normal form games

**When can two coalitions combine their guarantees?**

Agents choose pure actions simultaneously. A coalition has power over a goal if one choice of its members' actions ensures the goal for every completion by outsiders. This is α-effectivity.

## Can disjoint teams guarantee the conjunction of goals each can secure alone?

Yes. Merge the two choices agent by agent. Every completion that respects their union respects each separate choice, so both goals hold.

[`superadditivity`](../../Philosophy/Logic/Studies/Games.lean#L108) · [Record](../../Catalog/logics/studies/results/logic-power-games-superadditivity.json)

## Can two pump crews secure both pumps if one controls the main selector and the other controls backup power?

Yes. Each crew starts its local pump. The north crew selects north on the main supply while the south crew enables backup.

[`independent_crews`](../../Philosophy/Logic/Studies/Games.lean#L145) · [Record](../../Catalog/logics/studies/results/logic-power-games-independent-crews.json)

## What if both crews rely on the same selector and an outsider controls backup?

Each crew can guarantee its own pump by directing main power to it. The outsider can leave backup off, so the crews together cannot guarantee both pumps even though both can run.

[`shared_selector`](../../Philosophy/Logic/Studies/Games.lean#L157) · [Record](../../Catalog/logics/studies/results/logic-power-games-shared-selector.json)

## Scope

The examples concern one move with available action profiles. The proof constructs a merged profile using decidable membership in the first coalition. It does not assess incentives or enforce cooperation.

## Sources and credit

- [SEP · Reasoning About Power in Games](https://plato.stanford.edu/entries/logic-power-games/#Choi), §2.2, Choices. Paolo Turrini and Thomas Ågotnes introduce effectivity functions following Moulin and Peleg and give the superadditivity condition for disjoint coalitions.
- [SEP · Reasoning About Power in Games](https://plato.stanford.edu/entries/logic-power-games/#NonCoopGamesLogic), §3.2, Non-cooperative Games and Their Logic, Definition 12. Turrini and Ågotnes define power by fixing the coalition's actions before quantifying over outside choices.
- [Strategic Games and Truly Playable Effectivity Functions](https://home.ipipan.waw.pl/w.jamroga/papers/trulyplayable11aamas.pdf), Definition 6. The definition of α-effectivity uses partial strategy profiles. We specify a total profile and require agreement only on the coalition.

## Compare

[Modal logic of extensive games](logics-for-games.md)
