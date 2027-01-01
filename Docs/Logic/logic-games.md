[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Dialogue.lean) · [Client tests](../../Tests/StudyDialogue.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-games.json)

# Semantic evaluation games

**When can the verifier turn a true sentence into a winning plan?**

Over two objects the challenger chooses the value of each universal variable. The verifier chooses existential witnesses and disjuncts. A plan wins if every resulting atomic test holds. In a separate two-move game we can hide the opening choice.

## Does every true sentence in this two-object fragment have a winning verification plan?

Yes, and every winning plan implies truth. At each universal move the verifier prepares both continuations. At an existential move the verifier records a witness and the plan that works for it.

[`Evaluation.verification_iff_truth`](../../Philosophy/Logic/Studies/Dialogue.lean#L56) · [Record](../../Catalog/logics/studies/results/logic-games-evaluation-verification-iff-truth.json)

## Every bit is either zero or one. Can the verifier choose one of these two descriptions for all bits in advance?

No. The verifier can choose a true disjunct after seeing the bit. If a single disjunct must hold universally, the challenger can choose the other bit.

[`Evaluation.disjunction_timing`](../../Philosophy/Logic/Studies/Dialogue.lean#L87) · [Record](../../Catalog/logics/studies/results/logic-games-evaluation-disjunction-timing.json)

## Who can force a win when the verifier must match a hidden bit?

Neither player. A visible bit can be copied. With the bit hidden no single reply matches both possibilities, yet every opening still admits a matching reply.

[`Evaluation.hidden_match`](../../Philosophy/Logic/Studies/Dialogue.lean#L131) · [Record](../../Catalog/logics/studies/results/logic-games-evaluation-hidden-match.json)

## Scope

The truth equivalence covers positive formulas with full information on this domain. The hidden move is tested only for one universal followed by one existential.

## Sources and credit

- [SEP · Logic and Games](https://plato.stanford.edu/entries/logic-games/#SemGam), §3, Semantic Games for Classical Logic. Wilfrid Hodges and Jouko Väänänen explain Henkin's use of functions for replies to earlier choices and Hintikka's treatment of connective choices.
- [SEP · Logic and Games](https://plato.stanford.edu/entries/logic-games/#SemGamIF), §4, Semantic Games with Imperfect Information. Hodges and Väänänen give the hidden two-number matching game while discussing the independence restrictions of Hintikka and Sandu.

## Compare

[Dependence logic](logic-dependence.md) · [Independence friendly logic](logic-if.md)
