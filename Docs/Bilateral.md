# Priest’s Logic of Paradox

**Can every classical tautology hold while modus ponens fails?** In Graham Priest’s Logic of Paradox (LP), the answer is yes for the material conditional. Write `A ⊃ B` for `¬A ∨ B`. The formula `(p ∧ (p ⊃ q)) ⊃ q` is valid in LP. Yet the inference from `p` and `p ⊃ q` to `q` can fail. [Priest, 1979, §V, pp. 227–228](https://grahampriest.net/?ddownload=793#page=9) treats these as two different questions.

## One assignment explains both failures

Call a formula *designated* when it has truth among its values, even if it also has falsity. An inference succeeds when every admissible assignment designating all the premises also designates the conclusion. Validity of a formula is the special case with no premises.

Take two atoms. Give `p` both truth and falsity, and give `q` falsity alone. Negation exchanges truth and falsity, so `¬p` has both. The disjunction `¬p ∨ q` gets truth from its first disjunct.

| Inference | Designated premises | Undesignated conclusion |
| --- | --- | --- |
| Explosion | `p`, `¬p` | `q` |
| Material detachment | `p`, `¬p ∨ q` | `q` |

The same assignment refutes both rules in [Examples.lean](../Philosophy/Logic/Bilateral/Examples.lean). [Priest, preprint p. 35](https://hesperusisbosphorus.wordpress.com/wp-content/uploads/2012/03/priest-graham-paraconsistency-and-dialetheism.pdf#page=35) gives this example. We can explain the coincidence in general. Whenever `q` lacks truth, `¬p ∨ q` can get truth only from `¬p`. So the two rules have exactly the same countermodels for any fixed formulas in place of `p` and `q`. In [Consequence.lean](../Philosophy/Logic/Bilateral/Consequence.lean), `material_countermodel_iff` proves that equivalence. `detach_of_consistent` recovers detachment at any assignment where the antecedent cannot have both values. Other formulas may still have both.

## Three readings of the same language

[Semantics.lean](../Philosophy/Logic/Bilateral/Semantics.lean) records truth and falsity as separate Boolean components. Conjunction takes truth from both conjuncts and falsity from either. Disjunction takes truth from either and falsity from both. Only the permitted atomic assignments change.

| Reading | Components present at each atom | `A ∨ ¬A` always designated? | Explosion valid? |
| --- | --- | --- | --- |
| [First-degree entailment (FDE)](../Catalog/logics/bilateral/readings/fde.json) | Any subset, including neither | No | No |
| [LP](../Catalog/logics/bilateral/readings/lp.json) | At least one | Yes | No |
| [Classical](../Catalog/logics/bilateral/readings/bivalence.json) | Exactly one | Yes | Yes |

A value with neither component is a *gap*. A value with both is a *glut*. In this language without constants, assigning a gap everywhere gives every formula a gap. Consequently FDE has no valid formulas, though it supports inferences such as joining two conclusions into a conjunction (`entails_conj_iff`). Assigning a glut everywhere gives every formula a glut. Thus every set of premises has an LP model (`lp_satisfiable`). In the classical case, `A` and `¬A` have no joint model, so explosion holds vacuously.

## What carries over?

[Comparison.lean](../Philosophy/Logic/Bilateral/Comparison.lean) uses one observation twice. Adding components to atoms never removes a component from a formula (`eval_mono`).

**From classical logic to LP.** Start with an LP assignment and resolve each glut to truth alone. Every classical tautology has truth on this bivalent assignment, and restoring the deleted components preserves it. The converse follows because all bivalent assignments are allowed in LP. This proves the equivalence of LP and classical validity in this fragment (`lp_valid_iff_classical`). For arbitrary premises, resolving a glut can lose a premise such as `¬p`. Indeed, `lp_material_pair_iff_classical_entails` shows that the LP validity of `(A ∧ B) ⊃ C` tests **classical** consequence from `A` and `B`. This explains the opening example (`lp_detachment_formula`).

**From FDE to LP.** Adding `a ∨ ¬a` for every atom to the FDE premises selects exactly the LP models (`models_lp_iff`). For a particular inference, it suffices to add these premises for atoms in the **conclusion alone**. An FDE countermodel may still have gaps elsewhere. Fill them with gluts. All premises retain truth and the conclusion keeps its value. The result is an LP countermodel (`lp_iff_fde_with_conclusion_em`). The [tests](../Tests/Bilateral.lean) show why the choice of atoms matters. Even with `p` true only, a gap at `q` defeats `q ∨ ¬q`.

## What about the liar?

[Priest, pp. 223–224](https://grahampriest.net/?ddownload=793#page=5) considers a sentence that says of itself that it is false. If attributing truth preserves the sentence’s value, the [local question](../Catalog/logics/bilateral/readings/liar.json) is which values equal their own negation. FDE allows the gap and the glut. LP excludes the gap, leaving the glut. Bivalence excludes both. Equality matters here. Two material implications in opposite directions can hold between sentences with different values (`Counterexample.two_way_material`).

The equation is a hypothesis. This propositional fragment has no truth predicate, quantifiers or self-reference. **Paraconsistency** concerns the failure of unrestricted explosion. **Dialetheism** says that some contradictions are actually true. These proofs establish the former for LP and FDE and leave the latter open. [Priest, Tanaka and Weber, §1.1](https://plato.stanford.edu/entries/logic-paraconsistent/)

## Sources and review

[Asenjo, 1966, §1, p. 103](https://doi.org/10.1305/ndjfl/1093958482) gave earlier propositional tables allowing both truth values. We consulted the opening prose in transcription. [Priest’s later account, §4.4, preprint pp. 34–36, n. 87](https://hesperusisbosphorus.wordpress.com/wp-content/uploads/2012/03/priest-graham-paraconsistency-and-dialetheism.pdf#page=34) credits Asenjo and cautions that he left designation implicit. This matters because the same tables with different designated values can give different inferences. [Priest, 1984, §1, pp. 153–155](https://grahampriest.net/?ddownload=800) gives the relational presentation and distinguishes the material conditional from entailment. Stronger conditionals require separate tests.

[Belnap’s 1977 abstract](https://link.springer.com/chapter/10.1007/978-94-010-1161-7_2) motivates the database interpretation. [Shramko, 2020, pp. 1224–1226](https://kdpu.edu.ua/shramko/files/2020_Journal_of_Applied_Logics_First-degree_Entailment_and_Binary_Consequence_Systems.pdf#page=2) supplies the four-valued clauses and the one-premise test. We extend the test to arbitrary sets of premises. Our attribution to [Dunn, 1976, p. 156](https://doi.org/10.1007/BF00373152) is indirect through Shramko.

[Catalog records](../Catalog/logics/bilateral/) link readings to declarations in `Philosophy.Logic.Bilateral`. OpenAI Codex agents prepared the reconstruction, proofs, source comparison and review. Independent human review remains open.
