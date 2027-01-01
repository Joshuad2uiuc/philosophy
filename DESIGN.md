# Designing the Philosophy library

A reader should be able to accept an inference, dispute its assumptions and reuse the parts that survive. The code should make each of those moves possible. These guidelines apply when adding or revising an interface. Existing studies can migrate as their next use becomes clear.

## What belongs where?

| Question | Home | Example |
| --- | --- | --- |
| Which operation is common to several readings? | A small module under the subject that owns it | [Universal and existential modalities](Philosophy/Logic/Relational.lean) |
| Which relation, domain or premise does a reading choose? | Its argument or subject module | [Gettier's alternatives](Philosophy/Arguments/Gettier/Reconstruction.lean) |
| When can one result supply a premise for another? | A downstream paper or a module importing both | [Connections](Docs/Connections.md) |
| Which passage and whose reading does the result concern? | [Catalog](Catalog/README.md) | [Fitch result](Catalog/arguments/knowability/results/original-collapse.json) |
| Which behavior do downstream readers depend on? | An external Lean example in Tests | [Stability checks](Tests/ApiStability.lean) |

Keep imports flowing from applications to their prerequisites. A shared operation should build without the historical studies that motivated it. A translation may depend on both sides. Use the subject index and catalog to make a result discoverable in several places.

The [import check](Tools/architecture.py) reads the compiled module graph. `Philosophy.Foundation` and reusable modules under `Philosophy.Logic` must stay independent of `Arguments`, `Critiques` and `Connections`, even through private dependencies. `Logic.Studies` is a home for applications such as [testing the Barcan schemes against a varying-domain example](Philosophy/Logic/Studies/QuantifiedModal.lean). A new semantics can still choose its own primitives and prerequisites.

## Decide what to share

The [foundation audit](Docs/Foundations.md) and [family register](Docs/FoundationRegister.md) provide example clients and counterexamples for all hundred studies. After a full build and check, run `python3 Tools/reuse.py --family Chariot` to inspect a family’s matches and existing dependencies.

1. **Start with two uses.** Look in Lean, Foundation, Mathlib and the library. Write down a claim each client needs. A repeated word is weak evidence. A proof that works unchanged in both clients is strong evidence.
2. **Find the smallest common commitment.** Ask what removing a field would permit and what retaining it would exclude. Keep controversial assumptions visible at their first use. Define an alternative locally when the representations diverge.
3. **State the scope.** Specify the domain, evaluation point, allowed propositions and consequence relation. Distinguish truth at a world, validity across worlds and provability in a calculus. Say what happens for empty domains, missing witnesses and undefined values.
4. **Prove reuse.** For identical clauses, preserve the public names and argument order through thin definitions. For a translation, state the direction, restrictions and what is preserved. Show a boundary case where a stronger transfer fails. Leave independent semantics available.
5. **Separate the claim from its warrant.** A proof under assumptions leaves their justification open. Look for a model of the assumptions, a countermodel after removal, and hidden uses of the conclusion. Record which checks depend on the chosen logic.
6. **Protect published results.** Give a materially different claim a fresh catalog identity and link its predecessor. Where clients rely on the old statement, preserve it or document the migration. Revisit affected readings when a definition changes even if every theorem still compiles.

## Worked decision · What does a box mean?

The [Gettier reconstruction](Philosophy/Arguments/Gettier/Reconstruction.lean) takes the world before the claim. [Fitch](Philosophy/Arguments/Knowability/Reconstruction.lean) takes the claim first. Both quantify over every world reached by the supplied relation. The [modal](Philosophy/Logic/Studies/Modal.lean) and [epistemic](Philosophy/Logic/Studies/Knowledge.lean) studies use that same clause.

The shared [Relational](Philosophy/Logic/Relational.lean) module imports only Init. Each client still chooses the relation. Requiring reflexivity here would silently settle whether necessity entails actuality. The modal study proves exactly when that rule holds.

Try [the compiled example](Tests/Relational.lean) with `lake build Tests.Relational`. Read `r x y` as “from x, y is accessible.” In the one-world case, first give the world no outgoing edges. Every accessible world satisfies false and none witnesses true. Add the self-edge. Both answers reverse. The same file uses Gettier's monotonicity theorem directly in Fitch's vocabulary.

## Attribution

Our design adapts [MathEconLib's principles and provenance](https://github.com/matheconlib/matheconlib/blob/830ae6b911fd687c33b2ab08622a62d09da98cd5/DESIGN.md#provenance). Daniel Lyng developed the general principles, with feedback from Scott Duke Kominers, who developed the economic model principles. Their distinction between a model family and an instance informs our separation of a shared semantic operation from the reading that interprets it.

The [implementation notes](Docs/Design.md) cover the inventory and proof replay. The [review guide](Docs/Reviewing.md) describes how to challenge a proposed change.
