[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/QuantifiedLP.lean) · [Client tests](../../Tests/StudyQuantifiedLP.lean) · [Assumptions](../../Catalog/logics/studies/readings/quantified-lp.json)

# Quantifiers in LP and first-degree entailment

**When do conflicting statements about a group force a conflict about the same individual?**

Both logics allow support for and against a claim. First-degree entailment (FDE) also allows neither. A universal claim needs positive support at every instance, and one negative instance counts against it. An existential claim needs one positive instance, and negative support at every instance counts against it.

## One sample passed and one did not. Is any single result contradictory?

The two reports can concern different samples. Replace the second with a denial that any sample passed and the inference changes. Now every sample has negative support, including whichever one passed. Both LP and FDE force a shared witness.

[`Inspections.witnesses`](../../Philosophy/Logic/Studies/QuantifiedLP.lean#L152) · [`common_witness`](../../Philosophy/Logic/Studies/QuantifiedLP.lean#L134) · [`existential_clash`](../../Philosophy/Logic/Studies/QuantifiedLP.lean#L127) · [Record](../../Catalog/logics/studies/results/quantified-lp-inspections-witnesses.json)

## One sample passed and a second failed. Can asking whether any passed and whether all passed expose a missing third record?

No. Both answers stay fixed whatever the third record says. Asking whether every sample either passed or did not pass detects the gap. FDE can leave that claim unsupported. LP supports it even when the third result conflicts.

[`Inspections.hidden`](../../Philosophy/Logic/Studies/QuantifiedLP.lean#L184) · [`Inspections.complete_iff`](../../Philosophy/Logic/Studies/QuantifiedLP.lean#L163) · [`Inspections.lp_complete`](../../Philosophy/Logic/Studies/QuantifiedLP.lean#L168) · [Record](../../Catalog/logics/studies/results/quantified-lp-inspections-hidden.json)

## Can a class contain exactly the objects that do not contain themselves?

With a material biconditional, supporting this existence claim forces a contradiction about self-membership. LP always supports the claim’s denial too. The three-object model matches both signs of the membership rule exactly. A second model supports the same sentence while neither candidate matches both signs throughout.

[`Membership.material_limit`](../../Philosophy/Logic/Studies/QuantifiedLP.lean#L275) · [`Membership.self_member`](../../Philosophy/Logic/Studies/QuantifiedLP.lean#L228) · [`Membership.denial`](../../Philosophy/Logic/Studies/QuantifiedLP.lean#L239) · [`Membership.exact_column`](../../Philosophy/Logic/Studies/QuantifiedLP.lean#L250) · [Record](../../Catalog/logics/studies/results/quantified-lp-membership-material-limit.json)

## Scope

The study uses finite nonempty domains with binary predicates. It examines one proposed condition on membership. It leaves unrestricted comprehension and derivations for full first-order logic open.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#ManyValuLogi), §3.6, Many-Valued Logics. Graham Priest, Koji Tanaka and Zach Weber explain the propositional comparison between LP and Dunn’s relational semantics for FDE. The quantifier clauses come from the sources below.
- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#SetTheo), §2.3.2, Set Theory. The authors present Russell’s substitution into comprehension. We test a material reading of the biconditional against equality of both signs.
- [The Logic of Paradox](https://grahampriest.net/?ddownload=793), §III, pp. 224–225, clause (v) and the definition of the existential. Priest gives the three-valued universal clause and defines the existential by negating a universal denial. We prove that duality in the shared semantics.
- [40 years of FDE: An Introductory Overview](https://doi.org/10.1007/s11225-017-9748-6), §6.1, Dunn semantics, pp. 1042–1043, Definitions 35–36. The two quantifier clauses for each sign and the preservation of positive support guide this implementation. Bound variables use assignment slots.

## Compare

[Russell’s class and self-membership](russell-lp.md) · [A disputed catalogue entry](catalogue-fde.md)
