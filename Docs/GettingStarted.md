# Read a proof, then try one

[Browse 100 arguments](Arguments.md) · [Search the catalog](#look-up-a-reading) · [Use the library](#use-philosophy-in-a-lean-project) · [Check a contribution](#check-a-contribution)

## Does knowable mean known?

Suppose every truth could be known. Must every truth already be known? In [one reconstruction of Fitch’s paradox](../Catalog/arguments/knowability/README.md), the step that matters is applying the supposition to the claim “`p` is true and `p` is unknown.” Knowing that conjunction would require knowing `p` while failing to know it.

[Open the theorem `collapse`](../Philosophy/Arguments/Knowability/Reconstruction.lean#L124) and read the first line from left to right.

| Lean | What the reconstruction asks us to grant or conclude |
| --- | --- |
| [`AtTargets d k x`](../Philosophy/Arguments/Knowability/Reconstruction.lean#L61) | At every world accessible from `x`, what is known is true, and knowing a conjunction gives knowledge of both parts. |
| [`KP d k x`](../Philosophy/Arguments/Knowability/Reconstruction.lean#L43) | Every truth at `x` is known at some accessible world. The world can depend on the truth. |
| [`OP k x`](../Philosophy/Arguments/Knowability/Reconstruction.lean#L45) | Every truth at `x` is known at `x`. This is the conclusion. |

The [shorter proof `one_instance`](../Philosophy/Arguments/Knowability/Reconstruction.lean#L112) gets only as far as double negation. The next lemma [`stable_step`](../Philosophy/Arguments/Knowability/Reconstruction.lean#L118) makes the extra logical commitment visible. The classical version supplies it. A reader can question that step or restrict which propositions count as knowable.

## Look up a reading

The [result](../Catalog/arguments/knowability/results/original-collapse.json) points to a [reading](../Catalog/arguments/knowability/readings/original.json). In this case the reading credits Pavlović directly and identifies Fitch through that source. You can follow the links on GitHub. To search the entire catalog locally, use Git and Python 3.10 or newer.

```sh
git clone https://github.com/Joshuad2uiuc/philosophy.git
cd philosophy
python3 Tools/catalog.py --find "knowability collapse" --kind result
python3 Tools/catalog.py --show 01a2cf62-dda0-7077-8254-b3f4c0c9e313
```

The `--show` command accepts a catalog path as well as a permanent ID. It shows the proposed commitments, theorem name and cited passages. Searching and reading use the checked-out JSON files. They require no Lean installation and do not verify the proof.

## Use Philosophy in a Lean project

Here is a smaller question you can answer in a fresh project. If a claim holds in every world accessible from here, does it hold here? The answer turns on whether the current world is accessible from itself.

Install [Lean via elan](https://lean-lang.org/install/) and Git. In an empty directory, save the contents of [`lean-toolchain`](../lean-toolchain) in a file with that name. Create `lakefile.toml` with these contents.

```toml
name = "Reader"
defaultTargets = ["Reader"]

[[require]]
name = "Philosophy"
git = "https://github.com/Joshuad2uiuc/philosophy.git"
rev = "main"

[[lean_lib]]
name = "Reader"
```

Save [this checked example](../Tests/FirstSteps.lean) as `Reader.lean`.

```lean
module

import Philosophy.Logic.Studies.Modal

/-! Does a necessary claim hold at the present world? -/

open Philosophy.Logic.Studies.Modal

-- Supply the premise that each world can see itself.
private theorem with_self_access {W : Type} (r : W → W → Prop) (self : ∀ w, r w w) :
    ∀ p w, box r p w → p w :=
  (t_iff r).mpr self

-- In a one-world model with no edges, even falsehood is necessary.
private theorem without_access :
    ¬ (∀ (p : Unit → Prop) w, box (fun _ _ => False) p w → p w) := by
  intro rule
  exact rule (fun _ => False) () (fun _ edge => edge)
```

In a POSIX shell run the following command in that directory.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail
```

This example needs only the [modal study](../Philosophy/Logic/Studies/Modal.lean) and [relational semantics](../Philosophy/Logic/Relational.lean). Lake fetches the dependency sources. The environment variable skips the full Mathlib cache download for this small build. Keep `lake-manifest.json` with the project to preserve the resolved revisions. For an existing Lake project, add only the `[[require]]` block and check that the toolchains agree.

Read `box r p w` as “`p` holds at every world that `w` can reach.” The first proof uses one direction of [`t_iff`](../Philosophy/Logic/Studies/Modal.lean#L55). In the second, there are no edges. If the rule still worked, it would turn a vacuously necessary falsehood into a truth. Both the rule under its premise and the counterexample without it must compile.

## Check a contribution

From the **Philosophy checkout**, the focused build checks the example and [public contracts](../Tests/ApiStability.lean). The full check builds all modules, audits imports and axioms, validates the catalog and replays [the named proofs](Design.md#proof-replay). Run commands from a checkout you trust.

```sh
lake exe cache get Foundation.Logic.Semantics
lake build Tests.FirstSteps Tests.ApiStability --wfail
./Tools/check.sh
python3 Tools/proof_trace.py Knowability.Reconstruction.collapse --to Knowability.Reconstruction.one_instance --sources
```

The final command prints source locations and the route through `stable_step`. A proof trace describes this derivation. Other proofs may use different premises.

[Report a correction](https://github.com/Joshuad2uiuc/philosophy/issues/new?template=correction.yml) with a passage, a counterexample or a failed command. For a code change, follow the [contributor guide](../CONTRIBUTING.md). When citing a result, include its catalog ID and the Git revision, and credit the source and interpretation alongside [the software](../CITATION.cff).
