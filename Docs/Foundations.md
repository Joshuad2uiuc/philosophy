# Where the hundred arguments can share mathematics

The Gödel–Scott and Kant studies now share [five proofs](../Philosophy/Logic/Scott.lean). Fourteen other applications use [observation rules](../Philosophy/Logic/Observation/Basic.lean) to test whether a claim or value can be recovered after losing information. [Path translations](../Philosophy/Connections/Paths.lean) connect eighteen local definitions to three Mathlib closures.

[Find a family and its checked example](FoundationRegister.md) · [Read the design principles](../DESIGN.md) · [Follow existing dependencies](Connections.md)

This audit covers the formalizations at [20f89e5](https://github.com/Joshuad2uiuc/philosophy/tree/20f89e598dd58873c0e61b4f3dffd1cae923725d). The search table records that snapshot. [The original audit](https://github.com/Joshuad2uiuc/philosophy/pull/7) added comparisons in Tests. The sections below track how the library uses them. Source fidelity and the warrant for each premise still require independent review.

## Reuse decisions

### 1. Scott’s clauses and five shared proofs

The [existence reconstruction](../Philosophy/Arguments/Existence/Reconstruction.lean) credits the opening definitions and four lemmas to the Scott study. The search found a fifth matching statement in a later comparison. [These five clients](../Tests/Reuse/Scott.lean) use the Scott proofs directly in the other study’s vocabulary.

| Gödel–Scott | Existence | Shared result |
| --- | --- | --- |
| `positive_possible` | `t1` | A positive property can be instantiated under the stated positivity assumptions. |
| `point_essence` | `point_essence` | The point property is an essence at the given individual and world. |
| `ne_iff` | `ne_iff` | Necessary existence is equivalent to every accessible world being the current one. |
| `diagonal` | `diagonal` | The listed axioms and symmetry force accessibility onto the diagonal. |
| `godlike_essence` | `Exchange.essence` | Under the stated axioms, being Godlike is an essence of each Godlike individual. |

**Where to start.** Import `Philosophy.Logic.Scott` to use the five results with the [relational modalities](../Philosophy/Logic/Relational.lean). Its `positive_at` lemma comes from the [existence comparison](../Philosophy/Arguments/Existence/Readings.lean). Both studies keep their own bundles of premises, declaration names and argument order. A proof that explicitly simplifies a wrapper may need the underlying definition too, as in `simp [neg, Philosophy.Logic.Scott.neg]`.

**What the proof uses.** `ne_iff` can name a world by a property. A restricted property language needs its own argument. A world with no successors already satisfies the local test for necessary existence. For the stronger conclusion that the relation is exactly equality, `diagonal` uses A1a, A2, A5 and symmetry. After a full check, trace either study with `python3 Tools/proof_trace.py Existence.Reconstruction.diagonal --to Logic.Scott.point_essence` or substitute `Ontological.ScottKB.diagonal`.

**Failure to guard against.** Removing the requirement that an individual have its essence admits the empty property. The [Scott tests](../Tests/Reuse/Scott.lean) check both answers and include a two-world model in which the diagonal holds without one common bearer.

### 2. What survives a loss of information?

Suppose two cases look the same through a view. When must they give the same answer? The answer depends on the kind of question and which cases are allowed. Both modules use the namespace `Philosophy.Logic.Observation`.

| If the question concerns… | Use | What the proof requires |
| --- | --- | --- |
| A yes/no claim | `descends_iff` | Indistinguishable cases agree on the claim. |
| One-way preservation | `descends_iff_preserved` | Equality of observations lets us exchange the cases. |
| A subset of cases | `descends_on_iff` | Check agreement only inside the subtype of admissible cases. |
| An arbitrary value | `recovers_iff` | Equal observations give equal values. A fallback fills unused inputs. |
| A total decoder with possibly empty types | `recovers_iff_function` | Agreement and the existence of some function from observations to answers. |
| Only realized reports | `recovers_iff_of_surjective` | Every report has a witness. No fallback is required. |

**Claims.** [Basic](../Philosophy/Logic/Observation/Basic.lean) imports only Init. The rule constructed for the [chariot](../Philosophy/Arguments/Chariot/Reconstruction.lean) and the [consequence argument](../Philosophy/Arguments/ConsequenceArgument/Reconstruction.lean) accepts an observation when some case producing it satisfies the claim. Dream and Multiple Realizability use one-way preservation. The experience machine compares pairs of lives. [Mary](../Philosophy/Arguments/Mary/Reconstruction.lean) restricts the view to possible cases before applying the test. Truth at the actual case and a complete dossier still enter her physical-copy theorem separately.

**Values.** [Value](../Philosophy/Logic/Observation/Value.lean) uses Mathlib’s `Function.FactorsThrough` and `extend_apply`. [Twin Earth](../Philosophy/Arguments/TwinEarth/Reconstruction.lean), [Fission](../Philosophy/Arguments/Fission/Comparison.lean) and the [Bulgakov critique](../Philosophy/Critiques/Bulgakov/Judgment.lean) supply explicit defaults. Free Speech assumes an inhabited answer type. The Given uses a Boolean answer, the tense study supplies a profile, and Sense Certainty uses the date passed to the decoder. The [bat study](../Philosophy/Arguments/Bat/Reconstruction.lean) restricts reports to the image. The reader still needs a suitable concept for each experience.

**Boundary.** If there are no cases and no possible answers, agreement is vacuous. A single unused observation prevents a total decoder. With zero observations a total decoder exists. The [examples](../Tests/Reuse/Observation.lean) check both directions, collisions, admissibility and missing concepts. They also compare other uses that keep their own definitions, including the fixed actual class in Zombies and world-relative centers in the essential indexical.

### 3. Which paths count?

Preemption requires a chain of causes to contain at least one edge. In Naming a world reaches itself in zero steps. Informative Identity permits reversing a link between names. The [translations](../Philosophy/Connections/Paths.lean) state exactly which of these rules the local constructors permit.

| Local rules | Mathlib closure | Public theorem suffix | Cases |
| --- | --- | --- | ---: |
| Zero or more directed steps | `Relation.ReflTransGen` | `iff_refl_trans_gen` | 10 |
| At least one directed step | `Relation.TransGen` | `iff_trans_gen` | 4 |
| Reflexivity, reversal and composition | `Relation.EqvGen` | `iff_eqv_gen` | 4 |

**Using an existing proof.** Import `Philosophy.Connections.Paths` for all the named translations above. The following [compiled example](../Tests/Reuse/Paths.lean) joins paths that grow at opposite ends. It fixes the *same* relation `r` throughout. Anyone applying this to two historical readings still needs to justify sharing the relation.

```lean
module

import Philosophy.Connections.Paths
open Philosophy.Arguments

example {X : Type} {r : X → X → Prop} {x y z : X}
    (a : Naming.Reconstruction.Path r x y) (b : SecondWay.Reconstruction.Route r y z) :
    ChineseRoom.Reconstruction.Path r x z :=
  ChineseRoom.Reconstruction.Path.iff_refl_trans_gen.mpr
    ((Naming.Reconstruction.Path.iff_refl_trans_gen.mp a).trans
      (SecondWay.Reconstruction.Route.iff_refl_trans_gen.mp b))
```

**Adding a study.** Start with `module`. Use `import Philosophy.Logic.Paths` when only the proof needs [the path helpers](../Philosophy/Logic/Paths.lean). This keeps the extra names out of downstream modules. A file without `module` can still see private imports. Pass the induction rule directly, as in `(Logic.Paths.directed Path.rec).mp path`. Lean infers the constructors. Use `from_head` when the first edge is exposed, `nonempty` when a path must contain an edge and `reversible` for equivalence closure. A constructor with extra conditions may require a separate proof. The existing studies retain all their constructors and induction principles.

**Where the simple translations stop.** Six further results keep the original restrictions visible.

| Study | What survives translation |
| --- | --- |
| Conceivability | `Linked` follows pairs of worlds with a shared predecessor. A directed edge alone can fail this test. |
| Intellectualist Regress | A chain of *some* length gives reachability. A zero-step path need not supply a one-step guide. |
| Unreality of Time | Reaching a basic level within *some* budget leaves the required depth open. |
| Assertion | A path needs a starting judgment. Switching modes requires the separate link. |
| Death | Taking paths preserves the condition that time runs forward. |
| Ship of Theseus | Tolerance is closed under chains exactly at zero or at least the size of the ship. Two individually tolerable repairs can exceed the threshold together. |

The [tests](../Tests/Reuse/Paths.lean) also use the Second Way’s existing `local_grounding` to distinguish induction on predecessors from following a path. For the related question of how to interpret a single modal step, see [modalities](../Tests/Reuse/Modalities.lean).

## Other decisions supported by the tests

| Test | What survives the comparison | What can change the answer |
| --- | --- | --- |
| [Rankings](../Tests/Reuse/Rankings.lean) | Arrow’s voter rankings with ties and Sen’s admissible profiles translate both ways. | Sen’s social choice requirement allows outputs that no ranking represents. |
| [Choice](../Tests/Reuse/Choice.lean) | Maximality over a menu also describes supported answers in implicature. | The proposed answer must be on the menu. A greatest value can also fail to exist. |
| [Uniqueness](../Tests/Reuse/Uniqueness.lean) | Mathlib supplies left, right and two-sided uniqueness. | A unique output when present need never occur. Fusion and fission test different directions. |
| [Profiles](../Tests/Reuse/Profiles.lean) | Injectivity expresses identity from a complete profile on the chosen domain. | Unary features can miss a binary distinction. |
| [Order](../Tests/Reuse/Order.lean) | Order conditions describe admissible ballots, comparisons and nested sets of actions. | An asymmetric explanation relation can have a three-cycle. |
| [Questions](../Tests/Reuse/Questions.lean) | Falsifiability and inquiry use the same interpreter for fixed yes/no replies. | A respondent can change its reply to the same question. |
| [Inference](../Tests/Reuse/Inference.lean) | Closure rules transfer between the lottery and consequence studies. Several limit tests use Mathlib’s `eventually_atTop`. | The empty policy can reject truth. Eventual correctness allows early mistakes. |
| [Standards](../Tests/Reuse/Standards.lean) | Violinist and Shallow Pond supply inhabited standards for the Is–Ought clause. | Omitting the witness would let an empty standard require the impossible. |
| [Bilateral](../Tests/Reuse/Bilateral.lean) | Two support bits preserve evaluation of atoms, denial and conjunction. | A glut and a gap each separate consistency from completeness. |
| [Negation](../Tests/Reuse/Negation.lean) | Lean rejects a proposition equivalent to its own negation. | Object-language negation on pairs of supports has two fixed points. |
| [Weights](../Tests/Reuse/Weights.lean) | At unit prize and zero bonus, the Newcomb preference and the ravens confirmation test have the same determinant. | A bonus can reverse the preference. Confirmation can fall short of majority credibility. |
| [Totals](../Tests/Reuse/Totals.lean) | Lean’s `List.sum` works for holdings, ledgers, lottery draws and expanded populations. | Multiplicity matters. Equal totals do not fix the means of unequal populations. |

## What the search measured

The [numbered register](Arguments.md) identifies 100 families across 422 Lean files. Six supplemental divine-existence files sit outside that count. The search assigns a declaration to its defining module and filters generated declarations using the library inventory.

| At the audited revision | Examined | Members of matching groups | Groups spanning families | Families represented |
| --- | ---: | ---: | ---: | ---: |
| Definitions, including abbreviations | 8,572 | 570 | 157 | 86 |
| Theorem statements | 8,002 | 14 | 7 | 6 |

* **Use at the audited revision.** The inventory records public project references in compiled bodies separately from mentions in types. Gettier and Knowability use `Logic.Relational`. No numbered family directly refers to a public body in another numbered family under this filter. Modules outside the hundred refer to seven families. These counts exclude Tests, Lean and dependency packages.
* **Matching.** [FindReuse](../Tools/FindReuse.lean) normalizes universe parameter names, strips annotations, expands project abbreviations and unfolds up to two further layers of project definitions. It groups similar expressions, then checks original types with the kernel. For definitions it also checks the constants themselves. Confirmed definition representatives can expose more matches on a later pass. For theorems only the statements are compared.
* **Limits.** The search can miss reordered arguments, different encodings, restricted domains and logically equivalent claims. The largest group consists of 37 names for `Bool × Bool`. Keep those local names when they explain different things. All 14 families with no definition match have a checked comparison in the register.
* **Review.** Each register entry points to a declaration used in a compiled test. Lean checks the displayed implication, equivalence or counterexample. A use of a declaration does not establish that a premise is necessary or that two interpretations mean the same thing.

**Reading the counts after extraction.** All seven pairs still match because the public statements stayed in place. The proof bodies now call common results. To check the distinction, compare the final two traces below. The first starts at a policy for Fission and the second starts at a decoder for Twin Earth. Both end at the same theorem.

## Reproduce the audit

Run from the repository root. The full check rebuilds the inventory and the temporary match groups under `.lake/`, verifies the register against Lean’s reference index, checks the catalog and replays the library proofs.

```sh
./Tools/check.sh
python3 Tools/reuse.py
python3 Tools/reuse.py --family Chariot
python3 Tools/reuse.py --all
python3 Tools/proof_trace.py Fission.Comparison.policy --to Logic.Observation.recovers_iff
python3 Tools/proof_trace.py TwinEarth.Reconstruction.decoder_iff --to Logic.Observation.recovers_iff
```

For a focused review, run `lake build Tests.Reuse.Scott Tests.Reuse.Observation Tests.Reuse.Paths --wfail`. After changing Lean source locations, rebuild and refresh the line links before running the full check. Review any changed recommendations by hand.

```sh
lake build Philosophy Tests --wfail
lake env lean -DwarningAsError=true Tools/Inventory.lean
python3 Tools/reuse.py --refresh-links
```

The comparison method follows the [MathEconLib-inspired design guidance and attribution](../DESIGN.md#attribution). The linked studies and their catalog records credit the sources, interpreters and earlier formalizations. The path adapters use Mathlib’s `Logic.Relation` by Johannes Hölzl and the local induction rules. The value proofs use `Logic.Function.Basic` by Johannes Hölzl and Mario Carneiro. The probes use Lean, Mathlib and the existing project modules. Codex assisted with the scan, comparison proofs and recommendations.
