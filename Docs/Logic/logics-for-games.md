[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Games.lean) · [Client tests](../../Tests/StudyGames.lean) · [Assumptions](../../Catalog/logics/studies/readings/logics-for-games.json)

# Modal logic of extensive games

**How does the order of moves affect what a player can guarantee?**

Two players move on a finite binary tree with perfect information. A player needs a winning continuation on some branch at their own turn and on every branch at the other player's turn.

## Can the courier guarantee passage when a guard blocks one of two roads?

Yes if the guard chooses first. The courier can then take the other road. When the courier moves first, the guard can block the chosen road.

[`roads_order`](../../Philosophy/Logic/Studies/Games.lean#L72) · [Record](../../Catalog/logics/studies/results/logics-for-games-roads-order.json)

## If each terminal result gives victory to exactly one side, must someone have a winning strategy?

Yes for decidable terminal goals. At a fork the mover takes a winning branch if one is available. Otherwise the opponent can win on both branches. Induction gives exactly one side a guarantee.

[`determined`](../../Philosophy/Logic/Studies/Games.lean#L40) · [Record](../../Catalog/logics/studies/results/logics-for-games-determined.json)

## Can each side avoid defeat while neither can force victory?

Yes when a draw is possible. The courier can offer a choice between courier victory and a draw. The guard can secure a draw in either subtree. Neither player can force the other to lose.

[`neither_forces_victory`](../../Philosophy/Logic/Studies/Games.lean#L85) · [Record](../../Catalog/logics/studies/results/logics-for-games-neither-forces-victory.json)

## Scope

The trees have no hidden moves, simultaneous turns or chance nodes. A guarantee concerns a terminal goal and makes no prediction about preferences.

## Sources and credit

- [SEP · Logics for Analyzing Games](https://plato.stanford.edu/entries/logics-for-games/#ModaLogiExteGame), §2.4, Modal Logic of Extensive Games. Johan van Benthem and Dominik Klein relate the box and diamond clauses to winning strategies and explain the complementary goals behind finite determinacy.

## Compare

[Coalition power in normal form games](logic-power-games.md)
