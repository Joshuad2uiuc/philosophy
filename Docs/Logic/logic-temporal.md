[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Time.lean) · [Client tests](../../Tests/StudyTime.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-temporal.json)

# Temporal logic on runs and branching trees

**What can we establish by following a run, and when do we need to know which choices remain open?**

Time advances in discrete ticks. Strong until requires a goal at some tick, possibly now, and a condition at every preceding tick from now on. Branching examples let either of two inputs occur at each step and expose only a red or green light.

## Does the rule that a reply comes now or the quiet wait continues next tick guarantee a reply?

No. On a permanently quiet line with no reply, declaring success at every tick satisfies the recursive equation. Strong until excludes that solution by requiring an actual reply.

[`unanswered`](../../Philosophy/Logic/Studies/Time.lean#L66) · [Record](../../Catalog/logics/studies/results/logic-temporal-unanswered.json)

## A gate must stay shut until a request, then until clearance. Can the second requirement start one tick after the request?

Starting immediately keeps the gate shut until clearance. A one-tick delay permits it to open at the request on tick 1, close at tick 2 and receive clearance only at tick 3.

[`delayed_handoff`](../../Philosophy/Logic/Studies/Time.lean#L93) · [Record](../../Catalog/logics/studies/results/logic-temporal-delayed-handoff.json)

## Can two lights have identical possible color sequences while only one always retains a chance of green after the first input?

Yes. Both show red twice and then a permanent color. The first controller can already have committed to red after one input. The second still allows green after either first input, which is what AX EX green tests.

[`Tree.hidden_choice`](../../Philosophy/Logic/Studies/Time.lean#L198) · [Record](../../Catalog/logics/studies/results/logic-temporal-tree-hidden-choice.json)

## Scope

The comparison concerns observations of the light alone. It checks the next-step fragment of CTL on two controllers and makes no claim about observations of hidden settings.

## Sources and credit

- [SEP · Temporal Logic](https://plato.stanford.edu/entries/logic-temporal/#LinTimTemLogLTL), §4.3, The linear time temporal logic LTL, fixed point and leastness rules for until. Valentin Goranko and Antje Rumberg present Pnueli’s linear time setting and distinguish the unfolding equation for until from the rule selecting its least solution.
- [SEP · Temporal Logic](https://plato.stanford.edu/entries/logic-temporal/#ComTreLogCTLCTL), §5.4, The computation tree logics CTL and CTL*, path quantifiers and next time. The authors describe Emerson and Clarke’s CTL, where successive temporal operators can quantify over different paths.
- [The Planning Spectrum — One, Two, Three, Infinity](https://www.cs.rice.edu/~vardi/papers/lics03rj2.pdf), pp. 5–6, definitions 4–7. The semantics distinguish a property of an infinite word from path quantification at a node of a labeled tree.

## Compare

[A lookout today and a sea battle tomorrow](battle-fde.md) · [Future contingents in branching time](future-contingents.md) · [Propositional dynamic logic and repetition](logic-dynamic.md)
