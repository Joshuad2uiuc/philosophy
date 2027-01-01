[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Dialogue.lean) · [Client tests](../../Tests/StudyDialogue.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-dialogical.json)

# Dialogical logic with one challenge per statement

**How can a proponent defend a conjunction when each atomic assertion must first come from the opponent?**

Both repetition ranks are fixed at one. The opponent challenges an implication by stating a conjunction of two atoms. The proponent may request one of those atoms or defend the consequent. If the consequent is a conjunction, the opponent chooses the conjunct to request.

## Which atomic conclusions can the proponent defend from a conjunction?

Exactly its conjuncts. Requesting the appropriate side makes the opponent state that atom. After that request the proponent can copy only the atom obtained.

[`Debate.projection`](../../Philosophy/Logic/Studies/Dialogue.lean#L180) · [Record](../../Catalog/logics/studies/results/logic-dialogical-debate-projection.json)

## Can the proponent defend B and A from A and B with just one request?

Yes. State the new conjunction, wait for the opponent to select a side and request that atom from the original conjunction. An early request cannot cover both choices when A and B differ.

[`Debate.wait_to_query`](../../Philosophy/Logic/Studies/Dialogue.lean#L193) · [Record](../../Catalog/logics/studies/results/logic-dialogical-debate-wait-to-query.json)

## What blocks replacing B by a fresh atom C in the conclusion?

The opponent can demand C, which neither original conjunct supplies. Removing only the requirement to copy a previously stated atom makes that defence possible.

[`Debate.fresh_conjunct`](../../Philosophy/Logic/Studies/Dialogue.lean#L204) · [Record](../../Catalog/logics/studies/results/logic-dialogical-debate-fresh-conjunct.json)

## Scope

Only implications with a two-atom conjunction as antecedent and an atom or pair of conjoined atoms as consequent are covered. Forced replies are compressed into single steps. The tests leave the general choice of ranks and full dialogical validity open.

## Sources and credit

- [SEP · Dialogical Logic](https://plato.stanford.edu/entries/logic-dialogical/#RuleGamePlayLeve), §2.1.1, The rules of the game, particle rules and SR0–SR3. Nicolas Clerbout and Zoe McConaughey present the rules of the Lorenzen and Lorenz tradition, including projection by requesting an atom, the rank bound and the formal rule governing atomic assertions.
- [SEP · Dialogical Logic](https://plato.stanford.edu/entries/logic-dialogical/#StraLeve), §2.1.2, The strategy level. Clerbout and McConaughey distinguish a winning play from a strategy covering every challenge. The two branches of a conjunction defence implement this requirement.
- [Finiteness of Plays and the Dialogical Problem of Decidability](https://www.collegepublications.co.uk/downloads/ifcolog00001.pdf#page=129), p. 119, SR2 and SR3. Clerbout's classical presentation confirms the prior atomic assertion requirement and terminal victory rule. The fragment uses the SEP entry's intuitionistic play rule for challenges and answers.

## Compare

[Medieval obligationes and the order of replies](obligationes.md) · [Natural deduction](natural-deduction.md)
