# Contributing

Small, independently reviewable changes are welcome. A source correction, counterexample, alternative reading or test can be useful even if you do not write Lean.

## Propose a change

1. Identify the question and the claims or declarations it affects. For a textual proposal, include the work, location and prior scholarship. Say which sources you consulted directly.
2. State what should follow and what should remain open. Explain any new assumptions. Preserve serious rival readings and credit earlier reconstructions.
3. For a change to a definition, list affected claims and give a distinguishing example. Keep changes to a target visible to reviewers. A weaker claim needs its own identity.
4. For code, run `./Tools/check.sh` and summarize the evidence and remaining limits in the pull request. For discussion alone, [open an issue](https://github.com/Joshuad2uiuc/philosophy-in-lean/issues/new).

## Place code by dependency

- Give each reusable module one home under `Philosophy/`. Use `UpperCamelCase.lean`, a descriptive namespace and `snake_case` theorem names. Follow [Mathlib conventions](https://mathlib.org/contribute/naming.html) when applicable.
- Begin with `module`. Import the smallest set of modules you need. Expose the intended API through `Philosophy.lean`. Use scoped notation and local instances for choices that other contributors may dispute.
- Use Foundation when it helps. An independent semantics may import Lean alone or a different library. Explain assumptions about worlds, domains, connectives and consequence. Show what translations preserve before relying on them.
- Keep historical and philosophical commitments explicit as parameters or hypotheses. Avoid global axioms, unfinished proofs and unreviewed changes to shared definitions.
- Add tests in `Tests/`. Pair a successful case with a nearby failure when possible. A tactic failing to find a proof leaves the question open. Use a checked counterexample to establish failure.
- Use parameters for ordinary variations. Give independent definitions, proof methods or alternative readings descriptive names. Avoid numbered trial files in the public API.

## Review

Review formal validity and source correspondence separately. Check nonvacuity, the precise scope of the conclusion and how the result changes under weaker assumptions. Inspect all affected interpretations when a shared definition changes, even when the code still builds.

Record human and tool contributions accurately. Distinguish the source author, earlier interpreter, formalizer and reviewer. Include identifiers or links to earlier work and disclose substantive AI assistance. Only submit material you have permission to share. Keep private paths, personal notes and source scans out of the repository.
