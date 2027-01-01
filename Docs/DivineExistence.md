# Four arguments about divine existence

[Test six objections](Comparisons.md#ontological-arguments) or [try to supply the Cartesian possibility premise from Leibniz](Perfections.md).

A thought may supply a description without supplying an instance. These reconstructions ask which additional premise supplies a bearer, an actual instance or a cause. The conclusions differ even where two authors use a similar comparison.

Import `Philosophy.Arguments.DivineExistence.All`. Each of the following modules has its own namespace under `Philosophy.Arguments.DivineExistence`. They use Lean propositions and explicit predicates for each interpretation. Some proofs use classical contradiction. No historical premise is a global axiom.

| Module | What the premises yield | A distinction tested in Lean |
| --- | --- | --- |
| [Anselm](../Philosophy/Arguments/DivineExistence/Anselm.lean) | One maximal content is realized and its absence cannot be imagined | Actuality and imagined absence depend on different rankings |
| [Fifth](../Philosophy/Arguments/DivineExistence/Fifth.lean) | One bearer exemplifies the divine nature at every world | Separate instances of each perfection can leave the idea without a joint bearer |
| [Leibniz](../Philosophy/Arguments/DivineExistence/Leibniz.lean) | All perfections have a common possible bearer and, under further premises, an actual bearer | Every pair can have a witness while the whole collection has none |
| [Kalam](../Philosophy/Arguments/DivineExistence/Kalam.lean) | An occupied world with the stated episodes has a beginning and a distinct cause | Infinitely many individually caused episodes can occur in a world with no cause |

## Anselm and the two comparisons

[Proslogion II–IV, trans. Sidney Norton Deane](https://sourcebooks.web.fordham.edu/basis/anselm-proslogium.asp) distinguishes understanding words from understanding the thing. Chapter II compares existence in the understanding with existence in reality. Chapter III compares what can be conceived absent with what cannot. The [lost island objection and reply, Gaunilo §6 and Anselm III](https://sourcebooks.web.fordham.edu/basis/anselm-gaunilo.asp) raise the question of which descriptions can sustain these moves.

Here `Grasp` moves from verbal understanding to a conceivable content that no conceivable rival exceeds. An infinite ascending scale defeats that move while admitting the rest of the premises. `Envision` supplies a pictured counterpart to an unrealized content. The claim that this makes it greater requires `RealityRank`. Removing only this ranking lets the maximal content lack an actual instance even when its absence cannot be pictured. Removing only `AbsenceRank` leaves a realized maximal content whose absence can be pictured.

The combined theorem fixes a content. Its instance can vary across scenarios. The comparison establishes neither a unique individual nor an identification with God. There is also no assumed translation from what can be entertained to metaphysical possibility. This keeps the question separate from the Conceivability study of what a description licenses.

## Descartes and one bearer

[Descartes, Meditation V, Jonathan Bennett’s version, PDF pp. 25–26](https://www.earlymoderntexts.com/assets/pdfs/descartes1641.pdf#page=25) considers the objection that two features can be inseparable even if no instance exists. His reply appeals to the necessity belonging to the nature itself. The formalization makes two additions explicit.

1. Clarity warrants some possible instance. In `divided`, each perfection is exemplified somewhere, but no candidate exemplifies them jointly.
2. An instance retains the nature wherever it exists. In `changing`, one individual exists everywhere yet possesses wisdom only in the alternative world.

Existence at every world is the interpretation of a named feature. Counting it among the perfections is a further premise tested in `contingent`. With all premises, `common_bearer` yields one witness for all worlds. This is stronger than finding a witness in each world. The present argument uses no inference from the thinker's current activity in Meditation II. Its semantics is independent of the [Gödel–Scott reconstruction](../Philosophy/Arguments/Ontological/ScottKB.lean), which has its own definitions of essence and necessary existence.

## Leibniz and compatibility

[Leibniz, Ens perfectissimum existit, 1676, A VI,3 no. 80, §§13–17 and 22–25 in Monadica](https://monadica.org/t/2183-de-summa-rerum-piece-24-ens-perfectissimum) reasons about the alleged incompatibility of two simple qualities and extends the argument to any number of perfections. The reading uses the online Latin transcription and accompanying English rendering. It assumes the proposed analysis of a conflict applies to **every collection**, even an infinite one.

The countermodel `triple` has three candidates. Each of three qualities excludes just one different candidate. Every pair can be satisfied. The whole set excludes everyone even though no primitive opposition is recorded. This isolates the cost of the general analysis premise. A second test, `countermodel_without_existence_bridge`, grants joint possibility and treats existence as presence at the witnessing world. That does not carry the bearer to the actual situation. Even when presence transfers, stability of the bearer's perfections is an explicit hypothesis.

## Al-Ghazālī and the beginning of the world

[Moderation in Belief, trans. Aladdin M. Yaqub, First Treatise, First Proposition, PDF pp. 45–51](https://bayyinat.org/files/Iqtisad_ghazali_en.pdf#page=45) appeals to motion and rest and challenges a beginningless succession. [Yaqub’s interpretive essay, PDF pp. 212–213](https://bayyinat.org/files/Iqtisad_ghazali_en.pdf#page=212) explains the scope of the causal conclusion.

The model combines the bodies into one history on an integer clock. Every occupied time has an episode, each occurring episode has a first time, and an episode depends on the world. If the world had no beginning, every onset would have an earlier onset. Classical choice then constructs a descending sequence. Excluding such sequences is an explicit premise. The proof does not adjudicate the arguments about traversal, parity or celestial revolutions.

In the unbounded history, every episode is caused by its predecessor. The rule that every beginning has a distinct cause still holds. The world never begins and has no cause. In the started history, the world begins and has a cause. Nothing here establishes a particular identity or further attributes of the cause.

## Scope and checking

[Lineage](../Philosophy/Arguments/DivineExistence/Lineage.lean) presents shorter propositional reconstructions. Their whole-claim assumptions suppress details about individuals, time and evaluation. [The import tests](../Tests/DivineExistence.lean) instantiate the regress scheme with an explicit history and check witnesses and failures across all four readings. No general equivalence between the schematic and detailed versions is claimed.

[ReadingExamples](../Tests/ReadingExamples.lean) contains independent synthetic tests. The first five tables compare Boolean rules with stipulated verdicts. Repeated rows count separately. The rescue test then checks every menu, and the token attribution example varies ownership, scope and time. These are test fixtures outside the historical catalog.

```sh
lake build Tests.DivineExistence Tests.ReadingExamples --wfail
```

The [catalog](../Catalog/arguments/divine-existence) records separate source, reading and theorem links. These modules port existing Lean reconstructions. Codex assisted with the port, source checks, catalog and tests. Formal checks leave the historical readings open to independent review. A focused next test for Leibniz would grant compatibility of every finite subfamily and ask what extra principle yields a bearer for an infinite family.
