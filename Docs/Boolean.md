# Boolean regression tests

Can a conclusion survive a change in one assumption? The [100 topic modules](../Tests/Boolean/All.lean)
test that question in small, two-valued models. Each module contains its own vocabulary,
assumptions, alternative goals and examples. The tests import only `Init`.

Run one topic or all 100 from the repository root.

```sh
lake build Tests.Boolean.TwinEarth --wfail
lake build Tests.Boolean.All --wfail
```

## Read a change of assumption

In [Twin Earth](../Tests/Boolean/TwinEarth.lean), a novice consults one of two laboratories
on each of two visits. Does the novice's term pick out the same kind both times?

* In round 0 the laboratories agree and the local samples match. The novice follows the
  selected laboratory on each visit. `r0_premises_witness` shows these assumptions can hold
  together. `r0_conclusion_excluded` rules out a change of extension under those assumptions.
* Round 1 removes laboratory agreement. In `r1_conclusion_witness` the first lab chooses
  H₂O and the second chooses XYZ. Both local samples are XYZ. The novice switches from the
  first lab to the second and the extension changes.
* Round 12 tests a new claim under revised assumptions. The extension stays the same
  exactly when the laboratories agree. `r12_conclusion_excluded` rules out a counterexample
  to this equivalence. `r12_original_witness` still gives a counterexample to the initial
  claim that the extension stays the same.

The words “agreement” and “extension” interpret Boolean variables. Lean checks the
consequences of the formulas. Whether actual speakers defer in this way remains open.

## Read a theorem name

Round numbers start at `r0` in each module. Later changes accumulate. The comment before each
round records the change. The theorem statement repeats all the premises it uses. The
variables are local to each test. In a formula in the comments, `a` stands for `va` and
`v` stands for `vv`. The comments use ¬, ∧, ∨, → and ↔ for Boolean negation, conjunction,
inclusive disjunction, material implication and equality of truth values.

| Part of the name | Question the test asks |
| --- | --- |
| `premises` | Can the round's premises all hold? |
| `conclusion` | Can the premises hold while the current goal fails? |
| `original` | Can they hold while the initial goal fails? This check appears when the goal formula has changed. |
| `probe1`, `probe2` | Can the premises hold together with the displayed pattern P1 or P2? |

A `witness` gives a satisfying assignment in the order of the quantified variables.
An `excluded` result proves the tested conjunction false for every assignment. Thus a
conclusion witness is a counterexample. A probe marked **allow** calls for a witness.
A probe marked **forbid** calls for exclusion. Lean can verify a result that goes against
the proposed interpretation. Both outcomes belong in a regression suite.

## Check compatibility separately

Each module then asks whether the initial goal G and the probe requirements can coexist
without the round premises. Names list the selected requirements in lowercase.
G and the negations of forbidden patterns must hold on every retained assignment.
Each allowed pattern needs at least one retained assignment. The suffix `for_p1` or
`for_p2` identifies which allowed pattern needs a witness in that test. Different allowed
patterns may have different witnesses. With no allowed patterns, the test seeks any
assignment satisfying all selected requirements.

In Twin Earth, `g_p1_p2_for_p1_impossible` shows that P1 requires the very change of
extension that G rules out. The separate `g_p1_p2_for_p2_possible` shows that P2 is
compatible with G. Both tests matter when assessing the three requirements together.

Six modules also test a particular combination of premises. For example,
[Inquiry](../Tests/Boolean/Inquiry.lean) gives three ways to undo one change.
`combined` tests the chosen premises and each `revertN` restores just one clause to
the indicated reference round. In each group, the bare check tests satisfiability,
`failure` adds the negation of G, and `p1` or `p2` adds the corresponding pattern as
written, even for a forbidden pattern. In both families `possible` gives a witness
and `impossible` proves exclusion.

## Coverage and limits

The suite contains 6,331 checks across 1,359 rounds, 724 checks of compatibility and
60 checks of combined or individually reverted premises. All 1,359 rounds have a
premise witness. Of their current goals, 540 follow and 819 admit counterexamples.
These counts refer to the selected models and revisions. Multiple rounds can test
the same claim.

These AI-assisted reconstructions use hypothetical scenarios. The philosopher's name
identifies the topic. The choice of variables, constraints, probes and revisions belongs
to the reconstruction. A Boolean witness need not describe a possible history, a
realizable program or a defensible reading of a text. The suite establishes neither
historical attribution nor an equivalence to any richer formalization. It checks its
own formulas independently of changes to the library.
