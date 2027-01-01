# What can one proof borrow from another?

A later paper can reuse an argument, change one of its premises, or challenge the inference that got it there. The [Lean modules](../Philosophy/Connections/) distinguish those moves by proving what carries over and by exhibiting cases where a proposed translation fails. The [catalog](../Catalog/connections/readings/) records the assumptions and credit for these comparisons.

## When does a later proof depend on the earlier one?

| Papers | What the import supplies | What still needs checking |
| --- | --- | --- |
| [Gettier → Clark → Goldman](Knowledge.md) | The original rental rules out the car as the source of the truth. In the two-route case only the letter remains. | A letter can arrive without being used. A counterfeit may even be convincing. |
| [Multiple realization → two levels of possibility](Agency.md) | Putnam and Fodor provide antecedents. A machine realizing the same alarm in different ways permits the construction of branching histories in a model of List’s kind. | Restore a particular update and common input. The projected alarm can no longer split. |
| [List 2014 → the argument in 2019](Agency.md) | The six histories test when a proposition can be expressed at the other level. | A hidden physical tag defeats unrestricted expression without changing the agent’s options. |
| [Leibniz → Descartes](Perfections.md) | Leibniz’s joint possibility result supplies the possible instance used in the Fifth Meditation reconstruction. | The direction of feature inclusion matters. The conflict test is itself strong. |

The arrows indicate how we use results in Lean. The last one runs backwards in historical time. For challenges to premises and failed analogies, see the [three objection tables](Comparisons.md).

[Sharing a path proof](Foundations.md#3-which-paths-count) is a different kind of connection. A memory relation and a relation between names can both use equivalence closure while disagreeing about every edge. [The translations](../Philosophy/Connections/Paths.lean) state what the formal rules have in common.

Try these queries after building. The trace follows references inside compiled proofs. Each step includes the declaring file and, when Lean records it, the line of the name. Use `--sources` for linked readings and bibliographic evidence. To [look up a result](GettingStarted.md#look-up-a-reading) before building, use `python3 Tools/catalog.py --find` with its declaration name. An import or a mention in a theorem statement alone does not qualify.

```sh
python3 Tools/proof_trace.py Goldman.Barcelona.original --to Gettier.case_ii --sources
python3 Tools/proof_trace.py LeibnizBridge.common_bearer --to Leibniz.joint_possibility
python3 Tools/proof_trace.py Histories.FixedInput.alternative_alarm --to behavior_dissociates
python3 Tools/proof_trace.py Expression.Extra.preserved_split --to List.figures
python3 Tools/proof_trace.py MemoryIdentity.Reconstruction.smallest --to Logic.Paths.reversible
```

## Following a proof

After `./Tools/check.sh`, ask which results [Pust’s reconstruction](../Philosophy/Epistemology/SleepingBeauty/Pust.lean) uses.

```sh
python3 Tools/proof_trace.py Pust.three_policies
python3 Tools/proof_trace.py Pust.three_policies --to Elga.restriction --sources
```

One path runs through five declarations. Read it from the top to follow the dependency, or from the bottom to build the argument.

| Declaration | Work it does |
| --- | --- |
| `Pust.three_policies` | Compares three policies, two of which start with the very same weights. |
| `Lewis.shared_gain` | Uses both earlier derivations. Each yields an increase of one sixth after the news. |
| `Elga.one_third` | Combines Monday balance with equal weight on the Tails awakenings. |
| `Elga.monday_balance` | Requires equal Monday weights under the later half and the update equation. |
| `Elga.restriction` | Expresses what conditioning on Monday does to the odds. |

The [three papers](SleepingBeauty.md) motivate the reconstructions. The trace reports references in compiled Lean bodies, including uses through hidden helper lemmas. It ignores mentions confined to the statement. A reference alone establishes neither logical necessity nor a historical debt. The `--sources` option retrieves bibliographic credit separately.

[Returning to argument 70](../Philosophy/Connections/SleepingBeauty.lean) distinguishes the earlier conditional from the later judgment. Hold the waking and later judgments at one half each. With no Heads awakening on Tuesday, the update equation fails **exactly when Tuesday has positive weight**. This needs no equal split of the Tails awakenings. The fourth cell matters. `projection_loss` shows how discarding a possible Heads awakening on Tuesday can change the waking answer.

## The Liar

The [earlier truth graph](../Catalog/arguments/liar/README.md) has names, references and factual atoms. [LP and FDE](Bilateral.md) have propositional atoms with independent positive and negative components. [The translation](../Philosophy/Connections/Liar.lean) gives facts and names separate atoms and requires each name to agree with its defining formula on **both** components. It preserves evaluation and consequence over the resulting solutions. Turn the requirement into a pair of designated material implications and the verdict changes. One alias can be both true and false while its partner is false only. Both implications hold, yet the first alias no longer entails the second.

[Foundation can treat positive support as satisfaction](../Philosophy/Connections/Designated.lean). In this constant-free language, restricting valuations to LP gives the same supported conclusions as using FDE with excluded middle for every atom kept among the shared premises. This even survives replacing the local premises. A formula and its negation can hold together, so the classical truth condition for negation would be an extra assumption. Whether a real contradiction is true is a separate philosophical question.

## Defeasible reasons

[Argument 30](../Catalog/arguments/incompatibility/README.md) uses incompatible challenges. [The later calculus](Reasons.md) starts from judgments about reasons for and against claims. [One translation](../Philosophy/Connections/Reasons.lean) uses the older test to determine the atomic judgments of the new calculus. It works in both directions on finite displayed sequents, even when the background challenges are infinite. Try the [blackberry example](../Tests/ReasonsBridge.lean) to see why a clash involving three claims can matter.

The reverse question is harder. Can **every** such pattern of reasons be represented by using one translation per sentence and a fixed background in Foundation? [FixedModels](../Philosophy/Connections/FixedModels.lean) answers for finite lists of premises and a single conclusion.

* **A criterion.** Each premise must follow. Supplying grounds for all intermediate premises must license composition. Together these conditions suffice. A canonical model records the conclusions of a finite list. The construction adapts [Wójcicki’s account of closure bases, §§3.1–3.3](https://logic.amu.edu.pl/images/b/bb/Wojcicki-Lectures.pdf#page=12). It supplies no additional truth clauses.
* **A positive case.** If conflicts persist as claims are added, the translated incompatibility judgments meet the criterion. The proof reuses the earlier cut theorem.
* **A failure for consequence.** In [Hlobil’s base T](../Philosophy/Logic/Reasons/Controls.lean), `p` supports `q`. Adding `r` defeats it. A fixed class of models satisfying the extra premise could only shrink.
* **A failure even with a model requirement.** Requiring a model could explain a defeat by loss of satisfiability. A different test blocks that explanation. Here `p` supports `q` and `q, p` support `v`, yet `p` does not support `v`. In [Context](../Philosophy/Foundation/Context.lean), the first support would give a model of `p` and the second would allow discharge of `q`. That yields the forbidden result.

The last two tests constrain translations of individual claims. They leave open changing the interpretation with the context or representing a whole sequent as a new object. [Client tests](../Tests/Translations.lean) exercise both the positive and negative cases.

## Sources and responsibility

The case guides and [individual readings](../Catalog/connections/readings/) identify the source passages and prior scholarship. These cross-module comparisons are proposed formal reconstructions prepared with OpenAI Codex assistance. No independent human review is claimed.
