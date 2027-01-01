[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Obligations.lean) · [Client tests](../../Tests/StudyObligations.lean) · [Assumptions](../../Catalog/logics/studies/readings/obligationes.json)

# Medieval obligationes and the order of replies

**When you accept a supposition for the sake of argument, how far do your later replies bind you?**

In a disputation called positio, grant what follows from the accepted position, deny what conflicts with it and otherwise answer according to known fact. For Walter Burley the position includes earlier grants and the opposites of earlier denials. For Roger Swyneshed only the initial supposition counts.

## You are outside Rome and are no bishop. Suppose you are in Rome. Does it matter which claim comes first?

Try ‘Either you are outside Rome or you are a bishop’ before ‘You are a bishop’. Burley grants the first on ordinary facts and the second because it now follows. Reverse the order and he denies both. Swyneshed grants the disjunction and denies the bishop claim in either order.

[`Rome.order_matters`](../../Philosophy/Logic/Studies/Obligations.lean#L177) · [`swyneshed_answers`](../../Philosophy/Logic/Studies/Obligations.lean#L96) · [Record](../../Catalog/logics/studies/results/obligationes-rome-order-matters.json)

## Can a questioner force any concession under Burley’s rule?

With a false but possible supposition, exactly the claims compatible with it can be forced. Ask first whether the supposition is false or the target claim holds. The respondent grants this disjunction, leaving the target as the only option. No finite exchange can force an incompatible claim because some situation always fits the whole record.

[`forceable_iff`](../../Philosophy/Logic/Studies/Obligations.lean#L156) · [`bridge_forces`](../../Philosophy/Logic/Studies/Obligations.lean#L139) · [`burley_consistent`](../../Philosophy/Logic/Studies/Obligations.lean#L125) · [`remaining_iff`](../../Philosophy/Logic/Studies/Obligations.lean#L88) · [`reply_forced`](../../Philosophy/Logic/Studies/Obligations.lean#L60) · [Record](../../Catalog/logics/studies/results/obligationes-forceable-iff.json)

## Now suppose only that you are in Rome or are a bishop. Can you grant that disjunction and deny both parts?

Swyneshed allows all three replies. Each part is false in fact and neither follows from the disjunction alone. No situation fits the three answers together, although opposite claims still get opposite replies. Burley’s first denial of being in Rome obliges him to grant the bishop claim.

[`Rome.denied_disjuncts`](../../Philosophy/Logic/Studies/Obligations.lean#L188) · [`reply_opposite`](../../Philosophy/Logic/Studies/Obligations.lean#L103) · [Record](../../Catalog/logics/studies/results/obligationes-rome-denied-disjuncts.json)

## Scope

We model possible suppositions with a nonempty finite list of situations and assume every ordinary truth value is known. Doubt, changes of meaning and self-reference are outside this fragment. Checking whether one situation fits all replies is our modern test.

## Sources and credit

- [SEP · Medieval Theories of Obligationes](https://plato.stanford.edu/entries/obligationes/#WaltBurlStanTheo), §3, Walter Burley’s standard theory, rules 1–6, disputation D1 and the useful rule on compossibility. Mikko Yrjönsuuri presents the rules, the Rome and bishop example and Burley’s claim about what a false supposition can force. We add the reversed order and prove an exact bound in our model.
- [SEP · Medieval Theories of Obligationes](https://plato.stanford.edu/entries/obligationes/#ReviRule), §4, Revisions of the rules, discussion of Roger Swyneshed on positio and contradictory triads. Yrjönsuuri explains why Swyneshed disregards earlier replies and distinguishes a conflict among three answers from a direct contradiction between two.
- [Obligations, Additional Passages](https://www.st-andrews.ac.uk/~slr/Burley_Obligations_extra.pdf), §§3.128–3.137, especially §§3.130–3.131 and 3.136–3.137. Burley treats the case of accepting a disjunction and then facing its parts. His examples allow doubt. We adapt the case of two independent, known false disjuncts.
- [Roger Swyneshed’s Theory of Obligations](https://philpapers.org/archive/STURST.pdf), pp. 137–139, rules 1–3 and S1–S3, notes 6–9. Stump compares the two procedures and reproduces passages from Swyneshed. We read his rules through her account and Yrjönsuuri’s discussion.

## Compare

[Dialogical logic with one challenge per statement](logic-dialogical.md)
