[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Agency.lean) · [Client tests](../../Tests/StudyAgency.lean) · [Assumptions](../../Catalog/logics/studies/readings/stit.json)

# Logic of agency (STIT)

**When does guaranteeing an outcome by a choice count as seeing to it that it happens?**

At one moment, each move groups together the possible histories in which the agent makes it. Chellas STIT requires the outcome throughout the group for the actual move. Deliberative STIT also requires a history at that moment where the outcome fails.

## A clerk must route a parcel east or west and picks east. Does the clerk see to it that the parcel takes some route?

Yes on the Chellas reading. Deliberative STIT holds for the conjunction that the parcel goes east and takes some route. It fails for the second part alone because every available move sends the parcel somewhere.

[`Depot.route_choice`](../../Philosophy/Logic/Studies/Agency.lean#L55) · [Record](../../Catalog/logics/studies/results/stit-depot-route-choice.json)

## An operator leaves a gate on its timer and the gate opens. Did the operator refrain from ensuring it opened?

Only if the manual override worked. The timer could have left the gate closed. With a working override the operator passed up a guaranteed opening. With a dead override no move could guarantee it.

[`Gate.timer_release`](../../Philosophy/Logic/Studies/Agency.lean#L104) · [Record](../../Catalog/logics/studies/results/stit-gate-timer-release.json)

## Both dispatchers turn their switches on. Can the western dispatcher ensure that the eastern dispatcher guarantees a green signal?

Only if the switches are interlocked. The eastern switch alone sets the signal. With independent switches, west can stay on while east turns off. Interlocking rules out that combination and still allows both switches to be off.

[`Switches.interlock`](../../Philosophy/Logic/Studies/Agency.lean#L177) · [Record](../../Catalog/logics/studies/results/stit-switches-interlock.json)

## Scope

The model isolates a single moment and tests independence for two agents. The linked switches deliberately violate independence. These guarantees alone say nothing about intention or responsibility.

## Sources and credit

- [SEP · The Logic of Action](https://plato.stanford.edu/entries/logic-action/#StiSag), §1.2, The stit saga. Krister Segerberg, John-Jules Meyer and Marcus Kracht explain choice partitions, historical necessity and the Chellas and deliberative readings of seeing to it that an outcome holds.
- [The Deliberative Stit: A Study of Action, Omission, Ability, and Obligation](https://doi.org/10.1007/BF01306968), pp. 592, 596 (Figure 5), 603–604 and 636 (Lemma 3). Horty and Belnap test the inference from a conjunction to a conjunct, discuss Belnap and Perloff’s account of refraining and use the simultaneous availability of choices. The three scenarios and the test of independence using all predicates on histories are our constructions.

## Compare

[The logic of action and the frame problem](logic-action.md) · [Propositional dynamic logic and repetition](logic-dynamic.md)
