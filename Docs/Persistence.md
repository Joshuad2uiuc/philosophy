# Persistent evidence

[Persistence](../Philosophy/Logic/Persistence.lean) interprets propositional formulas on
reflexive, transitive frames. Evidence for each atom persists along the accessibility
relation. An implication must hold now and at every accessible stage. A disjunction
requires one disjunct at the stage in question.

```lean
module

import Philosophy.Logic.Persistence

open Philosophy.Logic.Persistence
open Form

example : valid [atom 0] (imp (atom 1) (atom 0)) :=
  .intro_imp (.use (.tail _ (.head _)))

example : ¬ valid [] (disj (atom 0) (imp (atom 0) bot)) :=
  counter [2] rfl
```

`valid Γ p` quantifies over every world in every such model. The first proof uses
the previous premise after adding the antecedent. In the second example, the atom
holds only at the west leaf. The root supports neither the atom nor its negation.

## Reading a certificate

Each countermodel row has one entry per atom, starting at zero. The root sees
itself and both leaves. Each leaf sees only itself. Masks 2 and 4 mark west and
east respectively, 6 marks both leaves, 7 marks all sites, and 0 marks none.
Missing entries default to zero. The proof `eval_spec` connects this calculation to
the semantics. A countermodel to `valid Γ bot` witnesses consistency of Γ.

In [MemoryIdentity](../Tests/Persistence/MemoryIdentity.lean), `stage_10` leaves
the two identifications unresolved at the root. Each branch settles a different
one. In `stage_11` an added decision about coaching suffices to prove the same
disjunction. The additional decision is a premise a reader can challenge.

## Provenance and replay

The [100 topic modules](../Tests/Persistence/All.lean) preserve two sets of
synthetic Lean certificates from the Second-pass experiments. Each module
records the original local scope and atom dictionary. Atom 0 encodes a, 1
encodes b and so on. The three-digit topic identifier and one-based certificate
index recover the earlier identifiers. For example, topic 058 maps `stage_10`
to `a058_10` and `menu_1` to `m058_1`. An index identifies a certificate.
Several questions or revisions can share one certificate.

| Series | Tests | Valid | Countermodels |
| --- | ---: | ---: | ---: |
| `stage_n` · constructive tests of revised premises, goals and added rules | 5,232 | 1,621 | 3,611 |
| `menu_n` · selected combinations of earlier assumptions | 908 | 671 | 237 |

Four topics had no additional menu certificate. These tests check the listed
claims and witnesses. Completeness of the original search, the suitability of
the premises and attribution to historical authors remain separate questions.

Run `lake build Tests.Persistence.All --wfail` to check both series.
