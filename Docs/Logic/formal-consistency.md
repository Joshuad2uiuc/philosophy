[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Consistency.lean) · [Client tests](../../Tests/StudyConsistency.lean) · [Assumptions](../../Catalog/logics/studies/readings/formal-consistency.json)

# LP with an explicit consistency operator

**Which consistency checks let us recover classical inferences from disputed reports?**

In the Logic of Paradox a sentence may have positive support, negative support or both. Consequence preserves positive support. The added formula ○A is true exactly when A has just one kind of support.

## One report says the alarm sounds, another says it is silent. Must the gate be open?

No. Both reports can hold with the gate closed. Add ○alarm and no assignment satisfies all three premises, so every conclusion follows. This is gentle explosion. Removing any one premise lets the gate stay closed.

[`alarm`](../../Philosophy/Logic/Studies/Consistency.lean#L95) · [Record](../../Catalog/logics/studies/results/formal-consistency-alarm.json)

## The parcel is north or south and a scan rules out north. Which check licenses south?

○north works. Checking south instead allows conflicting northern records with the parcel absent from south. Even ¬(north ∧ ¬north) holds in that case. With ○north the inference succeeds even if records at south conflict.

[`parcel`](../../Philosophy/Logic/Studies/Consistency.lean#L180) · [Record](../../Catalog/logics/studies/results/formal-consistency-parcel.json)

## Two instruments report power or signal and no power or signal. Must we settle the disputed power reading to infer a signal?

No. Checking each whole report suffices even with conflicting power records. Checking only the signal allows an absent signal with both reports disputed. More generally, checking every premise recovers exactly classical consequence in the original language.

[`Sensor.consensus`](../../Philosophy/Logic/Studies/Consistency.lean#L254) · [Record](../../Catalog/logics/studies/results/formal-consistency-sensor-consensus.json)

## General result

Certifying each premise restores Boolean consequence for the original language.

[`classical_recovery`](../../Philosophy/Logic/Studies/Consistency.lean#L224) · [Record](../../Catalog/logics/studies/results/formal-consistency-classical-recovery.json)

## Scope

The proof covers propositional LP° with negation, conjunction and disjunction. Classical recovery concerns premises and conclusions written without ○. Whether any contradiction is actually true remains open.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#LogiFormInco), §3.5, Logics of Formal Inconsistency. The tradition initiated by Newton da Costa motivates expressing consistency in the language, gentle explosion and classical recovery. The specific semantics here is LP°.
- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#ManyValuLogi), §3.6, Many-Valued Logics. Graham Priest’s LP supplies the three values, connective tables and designation rule.
- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#Dial), §1.1, Dialetheism. Priest, Koji Tanaka and Zach Weber distinguish a claim about consequence from the thesis that some contradictions are true.
- [Truth in a Logic of Formal Inconsistency: How classical can it get?](https://discovery.ucl.ac.uk/id/eprint/10066276/1/Paper%20with%20additions.pdf), §2.2, Definitions 11–13 and 16, Proposition 17, manuscript pp. 9–10. Picollo supplies the interpretation of ○ and tests all three pairs of premises with the same two atoms. The examples here use semantic consequence.

## Compare

[Which depot has the parcel?](parcel-lp.md) · [Priest’s minimally inconsistent LP](minimal-lp.md) · [Adaptive logic with two ways to handle conflicts](adaptive.md) · [What a second scan can undo](repairs.md) · [Two questions about a parcel](parcel.md) · [Bochvar’s weak Kleene logic (B₃)](bochvar.md)
