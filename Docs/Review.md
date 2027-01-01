# Adversarial review of the starter library

The baseline was [545e409](https://github.com/Joshuad2uiuc/philosophy/tree/545e409). The review used a separate checkout and synthetic records. No historical argument was evaluated. The same agent investigated the failures and prepared the changes. Independent review is still open.

## Findings

| Priority | Challenge and observed baseline | Change and remaining limit |
| --- | --- | --- |
| High | Adding a private axiom of type `False` and a theorem using it to `Tests/Independent.lean` left the entire check green. The public proofs were unaffected. | The inventory now audits test modules, including private declarations, and the catalog check reports missing test modules. Repeating the mutation raised a local axiom error. Only library theorems enter the second replay. |
| Medium | A reading with only an indirect citation passed validation. Its intermediary could be absent. | An indirect link must identify a distinct, directly consulted source on the same reading. The validator cannot confirm that a person consulted the text. |
| Medium | A synthetic result could cite the generated constructor lemma `Philosophy.Foundation.Context.mk.injEq`. | Exclude Lean-identified generated declarations and projections from catalog targets while retaining them in replay. The constructor lemma was rejected. An unrelated authored theorem can still pass. Compare the full type with the proposed claim. |
| Medium | The initial tests did not exercise premise discharge as a client of the library. | [Context tests](../Tests/Context.lean) now derive a conclusion through an intermediate premise. A point with value false refutes the conclusion when the grounding premise disappears. |
| Governance | Direct changes to main were possible and the template itself counted as prose. | A branch ruleset requires PRs and checks. The [format test](../Tools/test_contribution.py) rejects the untouched template. A filled template cannot certify quality. |

## What survived scrutiny

The two authored public theorems in the starter library establish countermodel refutation and discharge under one semantics. The latter requires both a derivation of the intermediate claim and a model for the remaining context. The initial replay checked seven roots, including five generated lemmas. Both checkers accepted the export. Run `./Tools/check.sh` to reproduce the checks on the current tree.

A satisfiable context containing the goal itself satisfies `Support`. This is a useful test of its limit. Reviewers still need to look for circularity, irrelevant premises and assumptions hidden in definitions. Conversely, the impossible context test demonstrates consequence without support. The [independent modal test](../Tests/Independent.lean) shows where reflexivity enters a rule and gives a one-world countermodel without it.

## Tests introduced with the argument collection

* One export command for the full library exceeded the operating system’s argument limit. Each batch now checks coverage by name and must pass both checkers. Tests include UTF-8 names, numeric parts, missing roots and an inventory of 100,000 synthetic names.
* A proof in the Sleeping Beauty revision reached an earlier result only through a hidden simplification lemma. The [composition tests](../Tools/test_proof_trace.py) check that path, cross-paper reuse, ambiguous names and the distinction between a reference in a proof and one confined to a type.
* Lean 4.37 generates an additional theorem named `ofNat_ctorIdx` for decidable equality on enumerations. The audit keeps it in replay and excludes it as a reading’s result.
* The [translation tests](../Tests/Translations.lean) include inconsistent premises, vacuous consequence, successful discharge and two limits on a fixed translation. These exercise the selected hypotheses, leaving other formalizations open.

## Review before merging

Read the statement and definitions before relying on replay. Compare the identified source passages independently. Ask which assumption could be weakened and whether a concrete model distinguishes the readings. Review changes to the checker, workflows, skill and dependencies themselves. A PR can propose changes to its own tests. A passing run alone cannot attest to the integrity of those changes.
