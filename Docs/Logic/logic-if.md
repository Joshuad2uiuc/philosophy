[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Teams.lean) · [Client tests](../../Tests/StudyTeams.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-if.json)

# Independence friendly logic

**Which responses can be guaranteed when some quantified inputs are hidden?**

The falsifier supplies universal inputs. Each existential response is a pure function of its visible inputs. A verifier wins by satisfying the final relation on every input.

## Can a verifier always copy a hidden bit?

Seeing the bit makes copying possible. In the hidden game no fixed guess always matches, and no input defeats every guess. Neither player has a pure winning strategy.

[`hidden_bit`](../../Philosophy/Logic/Studies/Teams.lean#L165) · [Record](../../Catalog/logics/studies/results/logic-if-hidden-bit.json)

## When can two separate responses disagree in exactly the cells marked in a two-by-two table?

Exactly when the two rows agree on whether their entries differ. Each response function sees only its own coordinate. The first row and first column force the remaining entry.

[`rectangle_iff`](../../Philosophy/Logic/Studies/Teams.lean#L183) · [Record](../../Catalog/logics/studies/results/logic-if-rectangle-iff.json)

## Can the two responses differ exactly when both input bits are true?

No, if each response sees only its own bit. They can differ exactly when the inputs differ. Letting just the first response see both inputs also solves the original task.

[`separate_inputs`](../../Philosophy/Logic/Studies/Teams.lean#L203) · [Record](../../Catalog/logics/studies/results/logic-if-separate-inputs.json)

## Scope

The games have an initial universal block and one or two existential responses. The strategies cannot use an earlier response as a signal. The team comparison for a single response uses choice to extend a strategy to unseen inputs.

## Sources and credit

- [SEP · Independence Friendly Logic](https://plato.stanford.edu/entries/logic-if/#Sem), §3.2, Semantics, strategy functions and the clauses for satisfaction and dissatisfaction. Tero Tulenheimo describes independence by restricting the arguments of strategy functions in the tradition of Jaakko Hintikka and Gabriel Sandu.
- [SEP · Independence Friendly Logic](https://plato.stanford.edu/entries/logic-if/#BasProNot), §3.3, Basic properties and notions, non-determinacy. Tulenheimo distinguishes failure of a verifying strategy from a winning strategy for the falsifier.
- [What kind of logic is “Independence Friendly” logic?](https://math.stanford.edu/~feferman/papers/hintikka_iia.pdf#page=3), pp. 2–3, formulas (3)–(6). The Skolem functions and Henkin branching prefix supply the information pattern for the two-response problems.

## Compare

[Dependence logic](logic-dependence.md) · [Semantic evaluation games](logic-games.md)
