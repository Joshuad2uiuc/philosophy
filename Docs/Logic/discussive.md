[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Discussion.lean) · [Client tests](../../Tests/StudyDiscussion.lean) · [Assumptions](../../Catalog/logics/studies/readings/discussive.json)

# Jaśkowski’s discussive logic

**What can a discussion support when participants disagree?**

Each participant is a world in one S5 cluster with universal accessibility. An assertion has support when it holds at some world. Separate assertions can have different witnesses.

## If two participants give opposite answers, does their discussion support every claim?

No. One world supports the claim and the other its denial. Neither supports their ordinary conjunction, and another assertion can be false at both worlds.

[`Cluster.divided`](../../Philosophy/Logic/Studies/Discussion.lean#L34) · [Record](../../Catalog/logics/studies/results/discussive-cluster-divided.json)

## Can the participants combine their contributions without asking anyone to accept both?

Yes. The discussive conjunction asks for a world supporting the first claim from which some world supports the second. In a universal cluster this is equivalent to separate support for the two claims.

[`Cluster.discussive_adjunction`](../../Philosophy/Logic/Studies/Discussion.lean#L46) · [Record](../../Catalog/logics/studies/results/discussive-cluster-discussive-adjunction.json)

## Can a material conditional and its antecedent have support while its conclusion has none?

Yes. One participant accepts the antecedent and a second rejects it, making the material conditional true there. The discussive conditional instead tests whether anyone supports the antecedent. Its witness must then support the conclusion.

[`Cluster.conditional_gap`](../../Philosophy/Logic/Studies/Discussion.lean#L61) · [Record](../../Catalog/logics/studies/results/discussive-cluster-conditional-gap.json)

## Scope

These tests cover pooled assertions, conjunction and detachment in a single cluster. Each world remains locally consistent. No completeness claim for a proof calculus is intended.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#DiscLogi), §3.1, Discussive Logic. Graham Priest, Koji Tanaka and Zach Weber explain Jaśkowski’s S5 interpretation, the failure of ordinary adjunction and the discussive connectives.
- [Axiomatisations of Minimal Modal Logics Defining Jaśkowski-like Discussive Logics](https://repozytorium.umk.pl/server/api/core/bitstreams/e0ce7521-ef69-4a52-b85e-2c4a5dcdeb34/content), Definition of discussive logic D₂, clauses 2(c)–(d) and rule RC. The translation puts possibility on the right conjunct and on the antecedent of the conditional. The outer possibility also applies to the whole conditional.

## Compare

[Rescher–Manor consequence from maximal consistent subsets](maximal-fragments.md) · [Preservationist forcing by minimum consistent covers](preservation.md)
