# Contributing

Small, independently reviewable changes are welcome. A source correction, counterexample, alternative reading or test can be useful even if you do not write Lean.

## Choose a starting point

* [Report a correction](https://github.com/Joshuad2uiuc/philosophy/issues/new?template=correction.yml) or send a focused PR. A source locator, a counterexample or a reproducible error helps the reviewer. [Find a record and try the first proof](Docs/GettingStarted.md) for a worked example.
* For a shared abstraction, a new dependency between areas or a change to a published claim, [propose the design](https://github.com/Joshuad2uiuc/philosophy/issues/new?template=design-proposal.yml). Link an existing discussion if it already covers the question. Plain language is welcome.
* For a study spanning several PRs, [start a research roadmap](https://github.com/Joshuad2uiuc/philosophy/issues/new?template=roadmap.yml). Split the work so each claim can be reviewed with its evidence.

Read the [design principles](DESIGN.md) before extracting shared definitions. For public interfaces, add a representative client or a [stability check](Tests/ApiStability.lean). Run `lake build Tests.ApiStability Tests.Relational` for a focused check. The full check includes both through the Tests target.

## Pull requests

Every change to `main` goes through a pull request, including changes by maintainers. Fork the repository if you lack write access, create a topic branch, push it to your fork and open a PR against `main`. Keep it current with `main` and resolve review conversations. The [branch rules](https://github.com/Joshuad2uiuc/philosophy/rules) require both `check` and `contribution`. No second reviewer is required while the project has one maintainer. Identify any independent review that is still needed.

Fill in the [template](.github/pull_request_template.md) under its four headings, in order. Use lower-level headings for subsections. Explain briefly when a section does not apply. You can check a draft locally with `python3 Tools/contribution.py path/to/body.md`. The format check runs again on edits. Reviewers judge whether the answers are adequate.

| Section | What a reviewer needs |
| --- | --- |
| What changes? | One question or problem, the affected artifacts and the proposed answer |
| Evidence | Checks actually run, a boundary case or objection and unresolved limits |
| Sources and credit | Relevant passages, earlier work, human roles and substantive tool assistance |
| Impact | Changed assumptions, affected declarations or readings and any required follow-up |

Agents should read [AGENTS.md](AGENTS.md). The [computational hermeneutics skill](skills/computational-hermeneutics/SKILL.md) is also a checklist for human reviewers. Use it for interpretive work.

## Propose a change

1. Identify the question and the claims or declarations it affects. For a textual proposal, include the work, location and prior scholarship. Say which sources you consulted directly.
2. State what should follow and what should remain open. Explain any new assumptions. Preserve serious rival readings and credit earlier reconstructions.
3. For a change to a definition, list affected claims and give a distinguishing example. Keep changes to a target visible to reviewers. A weaker claim needs its own identity.
4. For code, run `./Tools/check.sh` and summarize the evidence and remaining limits in the pull request. For discussion alone, [open an issue](https://github.com/Joshuad2uiuc/philosophy/issues/new).

## Place code by dependency

- Give each reusable module one home under `Philosophy/`. Use `UpperCamelCase.lean`, a descriptive namespace and `snake_case` theorem names. Follow [Mathlib conventions](https://mathlib.org/contribute/naming.html) when applicable.
- Begin with `module`. Import the smallest set of modules you need. Expose each library module with public declarations through a chain of `public import` statements from `Philosophy.lean`. A proof can still use a plain `import` for a dependency the module itself need not re-export. Use scoped notation and local instances for choices that other contributors may dispute.
- Use Foundation when it helps. An independent semantics may import Lean alone or a different library. Explain assumptions about worlds, domains, connectives and consequence. Show what translations preserve before relying on them.
- Keep historical and philosophical commitments explicit as parameters or hypotheses. Avoid global axioms, unfinished proofs and unreviewed changes to shared definitions.
- Add tests in `Tests/` and import each new module in [Tools/Inventory.lean](Tools/Inventory.lean) for the axiom audit. Use a named `private theorem` for a contract that should survive compilation for [replay](Docs/Design.md#proof-replay). Lean checks anonymous `example`s during the build. Pair a successful case with a nearby failure when possible. A tactic failing to find a proof leaves the question open. Use a checked counterexample to establish failure.
- Use parameters for ordinary variations. Give independent definitions, proof methods or alternative readings descriptive names. Avoid numbered trial files in the public API.

## Review

Follow the [review guide](Docs/Reviewing.md). Review formal validity and source correspondence separately. Check nonvacuity, the precise scope of the conclusion and how the result changes under weaker assumptions. Inspect all affected interpretations when a shared definition changes, even when the code still builds.

Record human and tool contributions accurately. Distinguish the source author, earlier interpreter, formalizer and reviewer. Include identifiers or links to earlier work and disclose substantive AI assistance. Only submit material you have permission to share. Keep private paths, personal notes and source scans out of the repository.
