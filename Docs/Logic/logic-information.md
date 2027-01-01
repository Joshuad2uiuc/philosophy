[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Channels.lean) · [Client tests](../../Tests/StudyChannels.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-information.json)

# Information flow through channels

**When does an observation in one part of a system tell us something about another part?**

Each component classifies individual tokens by type. A shared record in the core connects two tokens. A type on one side signals a type on the other if the translated implication holds for every core record and the tokens in question are connected.

## Which crate should be cold if scanner record 0 requests refrigeration?

The routing log links record 0 to crate 1, which is cold. Crate 0 shares the number and sits in the regular bay. A reverse inference also fails because crate 2 uses spare cold space without a request.

[`Parcels.matching_crates`](../../Philosophy/Logic/Studies/Channels.lean#L131) · [Record](../../Catalog/logics/studies/results/logic-information-parcels-matching-crates.json)

## If every alarm on the test bench indicates a high temperature, does the rule hold in the field?

The first sample includes a quiet reading and a genuine alarm. It misses a jammed sensor that sounds an alarm at a normal temperature, so the rule fails in the field.

[`Sensors.missing_fault`](../../Philosophy/Logic/Studies/Channels.lean#L186) · [Record](../../Catalog/logics/studies/results/logic-information-sensors-missing-fault.json)

## Must the bench include every field reading to verify all implications between its two labels?

No. Adding the jammed sensor covers every combination of labels found in the field. Day and night alarms have identical labels, so the night reading can be omitted. The enlarged sample now exposes the false implication.

[`Sensors.sufficient_sample`](../../Philosophy/Logic/Studies/Channels.lean#L203) · [Record](../../Catalog/logics/studies/results/logic-information-sensors-sufficient-sample.json)

## Scope

The results cover implications between single types in a two-component channel. They presuppose the classification and the connections and assign no probabilities to errors.

## Sources and credit

- [SEP · Logic and Information](https://plato.stanford.edu/entries/logic-information/#DisInfSysChaThe), §2.3, Distributed information systems and channel theory. Maricarmen Martinez and Sebastian Sequoiah-Grayson present Barwise and Seligman’s connections and constraints. Their question about translating constraints back motivates the calibration tests.
- [Information Flow](https://doi.org/10.1017/CBO9780511895968.005), Chapter 4, Classifications and Infomorphisms, p. 69, Definitions 4.1–4.2. An infomorphism translates types forward and projects tokens back. Its defining law ensures that the two ways of checking a classification agree.

## Compare

[Two reports of a train departure](dispatch-fde.md)
