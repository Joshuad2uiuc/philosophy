[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Propositions.lean) · [Client tests](../../Tests/StudyPropositions.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-propositional.json)

# Classical propositional logic

**What follows from the truth tables alone?**

Letters stand for whole sentences. Each assignment gives every letter one Boolean value. Negation, conjunction and disjunction determine the rest. A consequence must hold on every assignment that satisfies the premises.

## All humans are mortal and Socrates is human. Does conjunction alone yield his mortality?

It gives the first conjunct. With three independent letters both conjuncts can be true while the mortality of Socrates is false. Adding the rule that applies the general claim to Socrates makes the inference valid.

[`socrates`](../../Philosophy/Logic/Studies/Propositions.lean#L82) · [Record](../../Catalog/logics/studies/results/logic-propositional-socrates.json)

## Both p and q happen to be true. Can their present values tell us whether p entails q?

No. The pairs p, p and p, q give the same two inputs. The first entailment holds. For distinct letters a second assignment makes p true and q false, defeating the second entailment.

[`no_row_test`](../../Philosophy/Logic/Studies/Propositions.lean#L63) · [Record](../../Catalog/logics/studies/results/logic-propositional-no-row-test.json)

## Can a circuit built entirely from NAND gates match a nested formula on every input?

Yes. Feeding an input to both pins negates it. Negating the output of NAND gives conjunction, and feeding NAND two negated inputs gives disjunction. These replacements preserve every row through arbitrary nesting.

[`compile_correct`](../../Philosophy/Logic/Studies/Propositions.lean#L129) · [Record](../../Catalog/logics/studies/results/logic-propositional-compile-correct.json)

## Scope

The language leaves the internal structure of letters unanalyzed. The NAND translation covers formulas built from these operations and makes no claim about optimal circuit size.

## Sources and credit

- [SEP · Propositional Logic](https://plato.stanford.edu/entries/logic-propositional/), Opening discussion of Socrates. Curtis Franks contrasts extracting a conjunct with reasoning about the words inside it. We add an explicit conditional for the Socrates instance.
- [SEP · Propositional Logic](https://plato.stanford.edu/entries/logic-propositional/#MateCond), §2.1.4, The material conditional. Franks distinguishes the truth of a conditional from the relation of implication. We test what a single row can reveal about that relation.
- [SEP · Propositional Logic](https://plato.stanford.edu/entries/logic-propositional/#TrutFuncComp), §2.1.2, Truth-functional completeness. Franks credits Charles Sanders Peirce and Henry Sheffer with the observation that NAND alone suffices as a Boolean basis. We give a recursive translation.

## Compare

[Classical first-order quantification](logic-classical.md) · [Sentence connectives and their expressive limits](connectives-logic.md) · [Peirce’s Alpha existential graphs](peirce-logic.md)
