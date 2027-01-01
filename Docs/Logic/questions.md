[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Questions.lean) · [Client tests](../../Tests/StudyQuestions.lean) · [Assumptions](../../Catalog/logics/studies/readings/questions.json)

# Question entailment and overlapping answers

**When does settling one question settle another, and which questions admit a partition into exhaustive answers?**

A state lists the situations still possible. A partition question is settled when those situations agree on one answer. We also allow questions whose resolving states stay resolved as information grows, even if their maximal answers overlap.

## Does knowing which of the red and blue lines run tell us whether the red line runs?

Yes. Every full timetable settles the red line’s status. The reverse fails because the blue line can run or stay idle while red runs.

[`Issue.timetable`](../../Philosophy/Logic/Studies/Questions.lean#L49) · [Record](../../Catalog/logics/studies/results/questions-issue-timetable.json)

## Can a partition capture the question of whether a train will stop here if it runs?

No under this reading. Cancellation or stopping settles one way, and cancellation or passing settles the other. The states share cancellation, yet their union leaves both stopping and passing possible. A partition would have to count that union as settled.

[`Issue.no_partition`](../../Philosophy/Logic/Studies/Questions.lean#L103) · [Record](../../Catalog/logics/studies/results/questions-issue-no-partition.json)

## What changes once service is confirmed?

With cancellation ruled out, the conditional and the ordinary question of whether the train stops here have exactly the same resolving states.

[`Issue.running_train`](../../Philosophy/Logic/Studies/Questions.lean#L116) · [Record](../../Catalog/logics/studies/results/questions-issue-running-train.json)

## Scope

The train example treats cancellation as dispelling a conditional question. It leaves open the pragmatic difference between dispelling the issue and giving the requested information.

## Sources and credit

- [SEP · Questions](https://plato.stanford.edu/entries/questions/#ClaSemTheQue), §2.1.2, Partition semantics, particularly conditional question (9). Floris Roelofsen, writing §2 of the entry with Charles Cross, explains exhaustive answers and the challenge from answers that overlap where the condition fails.
- [SEP · Questions](https://plato.stanford.edu/entries/questions/#InqSem), §2.3.1, The basic system, closure under unions with a common member. Roelofsen describes downward closure and coverage in basic inquisitive semantics. We use the necessary condition on overlapping states to rule out a partition.
- [On the Semantics of Questions and the Pragmatics of Answers](https://stokhof.org/wp-content/uploads/2020/09/groenendijk-stokhof_sqpa.pdf), §1, p. 214 and §3, pp. 220–221, definition (7). Treats an exhaustive question as a partition and interprets refinement as implication between questions.

## Compare

[Dynamic predicate logic and pronoun reference](dynamic-semantics.md) · [Hilbert’s epsilon calculus](epsilon-calculus.md)
