# Reviewing a contribution

Start with what a reader would believe after reading the title. Compare that claim with the actual statement before examining the proof. Review only the dimensions you can assess and name the ones still open.

## Review order

1. **Read the sources.** Check the edition, passage, speaker and intermediary. Attribute the interpretive move to the right person. Label assumptions introduced by the formalizer. A misattributed conclusion warrants correction even if the proof checks.
2. **Read the statement.** Write the claim in ordinary language. Check quantifier order, domains, background logic and each assumption against the proposed reading. Look for disputed premises hidden inside a definition.
3. **Challenge the inference.** Can the premises hold together? Would the conclusion follow if a premise disappeared? Prefer a witness or a checked countermodel. See the [worked premise checks](Premises.md) for ways to test the difference. Failure to find a proof leaves the question open. For nonclassical systems explain the relevant notion of consequence.
4. **Try the public interface.** Import the smallest useful module as an outside reader. Use the theorem in a second setting or explain why reuse would change its meaning. Check affected translations, examples and catalog entries. See the [design guide](../DESIGN.md).
5. **Inspect verification.** Review changes to scripts, dependencies and workflows before executing them. Run `./Tools/check.sh` in a trusted checkout. Report missing checks. A proof trace shows which derivation was used. It cannot show that every derivation needs the same premise.

For a documentation correction, review the claim and links it touches. For a change to shared semantics, include the old and new statements, affected readers, a distinguishing example and a migration decision.

## When a stability check fails

Run `lake build Tests.ApiStability Tests.Relational`. [ApiStability](../Tests/ApiStability.lean) imports the public library and writes out selected expected types and formulas independently. For example, Fitch's collapse must still follow without an additional reflexivity hypothesis. If the old claim no longer holds, investigate before editing its test.

* An accidental change calls for restoring the original interface.
* A new reading can coexist with its predecessor under a distinct name and identity.
* An intentional correction needs a reason, a source or counterexample, a migration note and review of the proposed test change alongside the old target.

A pin checks that a particular use still type-checks. It can miss a change inside an unpinned definition, a renamed binder or a shift of interpretation. Review the meaning of the terms separately.

## Record the decision

State the strongest supported claim, evidence, any blocking concern and the smallest change that resolves it. Include file or passage references. Distinguish machine checks, source review and design judgment. An agent can compile examples and look for duplicated definitions. A human reviewer takes responsibility for source fidelity and the merge decision. Mark independent review as open when it has not happened.

## Credit

The review order and division of labor draw on [MathEconLib's reviewer handbook](https://github.com/matheconlib/matheconlib/blob/830ae6b911fd687c33b2ab08622a62d09da98cd5/docs/REVIEWING.md). Daniel Lyng, Bo Cowgill and Ruiz Chen's [API stability checks](https://github.com/matheconlib/matheconlib/blob/830ae6b911fd687c33b2ab08622a62d09da98cd5/ApiStability.lean) inspired the Lean examples. Our [design and roadmap forms](../.github/ISSUE_TEMPLATE) adapt the [MathEconLib contributors' proposal process](https://github.com/matheconlib/matheconlib/tree/830ae6b911fd687c33b2ab08622a62d09da98cd5/.github/ISSUE_TEMPLATE).
