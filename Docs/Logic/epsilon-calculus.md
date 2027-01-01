[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Epsilon.lean) · [Client tests](../../Tests/StudyEpsilon.lean) · [Assumptions](../../Catalog/logics/studies/readings/epsilon-calculus.json)

# Hilbert’s epsilon calculus

**What can we infer from a term that chooses a witness whenever one exists?**

Each predicate is a Boolean test on a nonempty domain. A choice function returns an object even when the test fails everywhere. The critical formula requires a successful choice whenever some object passes. Distinct descriptions may use different choice functions.

## How can one test decide whether anyone or everyone qualifies?

For existence, choose someone who qualifies if possible and test that person. For universality, ask for someone who fails and test whether that person qualifies. Both reductions work exactly when the choice function satisfies the critical formula. Always taking the first person can miss the only witness or the only exception.

[`quantifier_tests`](../../Philosophy/Logic/Studies/Epsilon.lean#L39) · [Record](../../Catalog/logics/studies/results/epsilon-calculus-quantifier-tests.json)

## Must two descriptions that fit exactly the same objects select the same one?

A shared choice function guarantees agreement. With independent functions and two eligible objects, opposite priorities give different answers. For a nonempty set, agreement across every pair of functions holds exactly when there is a unique eligible object.

[`forced_agreement`](../../Philosophy/Logic/Studies/Epsilon.lean#L118) · [Record](../../Catalog/logics/studies/results/epsilon-calculus-forced-agreement.json)

## Every reader who borrowed a book read it. Does that cover every borrowed book?

One choice can hide an unread book. Requiring the sentence under every choice function gives exactly the strong reading, since any borrowed book can have first priority. Two readers who borrowed the same pair and read opposite books each have a witness, yet no single shared selection works for both.

[`all_choices`](../../Philosophy/Logic/Studies/Epsilon.lean#L142) · [Record](../../Catalog/logics/studies/results/epsilon-calculus-all-choices.json)

## Scope

This study treats denotations of decidable predicates. Labels stand for descriptions with parameters held fixed. It leaves substitution, proof elimination and the full intensional term syntax open.

## Sources and credit

- [SEP · The Epsilon Calculus](https://plato.stanford.edu/entries/epsilon-calculus/#EpsiCalc), §2, The Epsilon Calculus. Jeremy Avigad and Richard Zach distinguish David Hilbert’s early dual convention from the witness convention in Wilhelm Ackermann’s dissertation. They explain quantifier reduction and the optional extensionality schema.
- [Semantics and Proof Theory of the Epsilon Calculus](https://richardzach.org/wp-content/uploads/2022/01/Zach-2017-Semantics-and-proof-theory-of-the-epsilon-calculus.pdf), Definitions 18 and 37–38. Zach presents total choice functions on extensions and a family indexed by term type and parameter values. Our labels retain only the distinction between descriptions.
- [SEP · The Epsilon Calculus](https://plato.stanford.edu/entries/epsilon-calculus/#EpsiOperLingPhilNonClasLogi), §7, Epsilon Operators in Linguistics, Philosophy, and Non-classical Logics. Avigad and Zach discuss how a pronoun can refer back to a choice restricted by the antecedent of a conditional.
- [Definite Descriptions and Choice Functions](https://idsl1.phil-fak.uni-koeln.de/sites/IDSLI/dozentenseiten/Heusinger/Publikationen/1999-1995/Heusinger1997_Definite_descriptions_choice.pdf), Example (32), especially (32d)–(32f). Von Heusinger contrasts a contextually selected witness with all possible choices and credits Gawron and colleagues and Chierchia for the strong reading. Our book example tests a shared policy whose only input is the set of borrowed books.

## Compare

[Question entailment and overlapping answers](questions.md) · [Dynamic predicate logic and pronoun reference](dynamic-semantics.md)
