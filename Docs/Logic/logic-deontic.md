[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Choice.lean) · [Client tests](../../Tests/StudyChoice.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-deontic.json)

# Deontic logic and contrary-to-duty obligations

**What should Jones tell the neighbors if he fails to go help them?**

At a fixed standpoint, obligation means truth at every acceptable world and permission means truth at some acceptable world. Standard deontic logic requires at least one acceptable world. The dyadic alternative ranks worlds and checks the best ones satisfying the condition.

## If I must mail the letter, does the obligation to mail it or burn it permit burning?

No. Mailing is the only acceptable outcome, so the disjunction holds at every acceptable world. Burning holds at none. Leaving the letter untouched shows that the disjunction itself is not a tautology.

[`Duty.ross`](../../Philosophy/Logic/Studies/Choice.lean#L37) · [Record](../../Catalog/logics/studies/results/logic-deontic-duty-ross.json)

## Can Jones’s four claims hold if the duty to tell follows from the duty to go, while staying home actually triggers a duty to stay silent?

Only with an empty set of acceptable worlds. The mixed formulation requires every acceptable world to have Jones both announce his visit and refrain from announcing it. Seriality rules this out.

[`Duty.mixed_iff_empty`](../../Philosophy/Logic/Studies/Choice.lean#L63) · [Record](../../Catalog/logics/studies/results/logic-deontic-duty-mixed-iff-empty.json)

## Does the conflict survive if we evaluate each duty among the best worlds satisfying its condition?

No. Going and calling ranks first. Among the two stay-home outcomes, silence beats a false announcement. Jones actually stays home, but that fact alone cannot turn conditional silence into an unconditional duty.

[`Duty.neighbors`](../../Philosophy/Logic/Studies/Choice.lean#L97) · [Record](../../Catalog/logics/studies/results/logic-deontic-duty-neighbors.json)

## Scope

The ranking is an explicit interpretation of Jones’s duties. The model leaves open how to choose that ranking and when an actual violation should change unconditional duties.

## Sources and credit

- [SEP · Deontic Logic](https://plato.stanford.edu/entries/logic-deontic/#SDLSema), §2.3, SDL Semantics. Paul McNamara and Frederik Van De Putte give the serial Kripke semantics for obligation and permission.
- [SEP · Deontic Logic](https://plato.stanford.edu/entries/logic-deontic/#RejeCorePrinSDLOBNECOBRM), §6.3, the inheritance principle and Ross’s paradox. Alf Ross’s letter example challenges weakening the content of an obligation.
- [SEP · Deontic Logic](https://plato.stanford.edu/entries/logic-deontic/#ChisPuzzSDL), §4.1, Chisholm’s Puzzle and SDL, first path. Roderick Chisholm’s four claims motivate the test of two different placements of the obligation operator.
- [SEP · Deontic Logic](https://plato.stanford.edu/entries/logic-deontic/#TwoTypeDetaTwoWaysEnriSDL), §4.2, Two Types of Detachment and Two Ways of Enriching SDL. The authors distinguish factual and deontic detachment and present Bengt Hansson’s best-world reading of conditional obligations.
- [Preference Semantics for Hansson-type Dyadic Deontic Logic](https://www.collegepublications.co.uk/downloads/handbooks00005.pdf#page=18), Example 1.1 and Figure 1, pp. 12–13. The four outcomes adapt Parent’s example. The Lean construction assigns each a numerical rank.

## Compare

[Input/output logics](input-output.md) · [A match that got wet](match-nmms.md) · [Mally’s deontic logic](mally-deontic.md) · [Preference logic and comparisons of outcome sets](logic-preference.md)
