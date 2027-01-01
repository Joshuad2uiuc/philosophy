# Which inferences survive?

[All studies](Logic.md) · [Index by SEP entry](Stanford.md)

A tracking report says a parcel is at the **north or south depot**. A scan says **it is not at north**. Is that enough to conclude it is at south?

Keep the words, the two reports and the truth conditions fixed. Change which combinations of evidence a location can have. A **gap** means neither sign has support. A **glut** means both do.

| Logic | Extra values allowed | Is “north or not north” guaranteed even before the reports? | Given both reports, must we accept “south”? | Lean |
| --- | --- | --- | --- | --- |
| Classical | None | Yes | Yes | [proof](../Philosophy/Examples/Parcel.lean#L101) |
| Priest’s Logic of Paradox (LP) | Glut | Yes | No | [proof](../Philosophy/Examples/Parcel.lean#L106) |
| Strong Kleene (K3) | Gap | No | Yes | [proof](../Philosophy/Examples/Parcel.lean#L109) |
| First-degree entailment (FDE) | Gap and glut | No | No | [proof](../Philosophy/Examples/Parcel.lean#L115) |

In LP a second scanner can support north as well. North now supports the first report all by itself, the negative scan still stands, and south can be false alone. The [countermodel](Logic/parcel-lp.md) explains why a negative scan and a requirement of consistency do different work.

All four logics [can satisfy the reports](Logic/parcel.md). Lean also checks the converse comparison. When atoms independently admit both ordinary values and only the optional gap and glut vary, [the two answers determine exactly which values are available](Logic/parcel.md). Drop that restriction and an empty set of admissible assignments passes both tests vacuously. The [client test](../Tests/ParcelExamples.lean) exhibits this boundary.

### Add a second scan

[Keep the negative scan and add a positive one](Logic/repairs.md). Before the update, three approaches support “south”. Afterwards, Priest’s minimal LP withdraws that inference. Two other approaches still accept it, along with every other conclusion. Their premises have become impossible to satisfy.

The proof of the initial agreement uses results from three separate modules. Follow the [consistency checks](Logic/formal-consistency.md), [minimal LP](Logic/minimal-lp.md) and [Bochvar’s truth preservation](Logic/bochvar.md) back to their assumptions.

## Priest’s Logic of Paradox

[Paraconsistency](https://plato.stanford.edu/entries/logic-paraconsistent/#Dial) allows a contradiction without making every claim follow. Dialetheism adds a philosophical commitment that some contradictions really are true. The examples test specific assumptions about truth and membership. They leave that philosophical commitment open.

| Study | Worked question |
| --- | --- |
| [The Liar and the truth teller](Logic/liar-lp.md) | If a sentence says of itself that it is false, does every sentence become true? |
| [Russell’s class and self-membership](Logic/russell-lp.md) | Suppose a class contains exactly those objects that do not contain themselves. Does it contain itself? |
| [Which depot has the parcel?](Logic/parcel-lp.md) | Tracking says the parcel is at the north or south depot. A scan says it is absent from north. Can we infer south? |

Try changing the treatment of the Liar in the [fixed point](Logic/kripke-truth.md) and [revision](Logic/truth-revision.md) examples. For conflicting reports, compare [minimizing contradictions](Logic/minimal-lp.md), [adding a consistency operator](Logic/formal-consistency.md) and [adaptive inference](Logic/adaptive.md).


## First-degree entailment

FDE can represent an empty file and a disputed file separately. The [shared semantics](Bilateral.md) keeps support for a statement separate from support for its denial.

| Study | Worked question |
| --- | --- |
| [A disputed catalogue entry](Logic/catalogue-fde.md) | Two catalogue extracts disagree about whether a book is listed. What can we infer before anyone checks the shelf? |
| [Two reports of a train departure](Logic/dispatch-fde.md) | Does pooling two reports give the same information as joining them with “or”? |
| [A lookout today and a sea battle tomorrow](Logic/battle-fde.md) | Can the log settle a claim containing tomorrow’s forecast while the forecast itself stays open? |

## Reasons and defeat

In [Hlobil and Brandom’s account](Reasons.md), a new reason can defeat an earlier inference. These examples give an explicit table of material reasons to Hlobil’s nonmonotonic, multisuccedent calculus (NMMS). Changing the table changes what can be derived.

| Study | Worked question |
| --- | --- |
| [A match that got wet](Logic/match-nmms.md) | Can more evidence first defeat a prediction and then restore it? |
| [Is the book on the shelf?](Logic/library-nmms.md) | When does a missing reason for a claim amount to a reason against it? |
| [Two buttons and a stage curtain](Logic/curtain-nmms.md) | If each button starts the motor, why might ‘raise or lower was pressed’ fail to establish motion? |

[Run a trace](Logic.md#checking-a-proof) to follow a theorem through its dependencies or [read the source index](Stanford.md).
