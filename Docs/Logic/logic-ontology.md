[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Ontology.lean) · [Client tests](../../Tests/StudyOntology.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-ontology.json)

# Quantifiers and ontological commitment

**What must exist in a model for a theory to be true?**

A theory incurs a commitment to a kind when it has a model and every model of it contains an object of that kind. A second comparison asks whether searching for a true instance among available terms can settle existence as reliably as ranging over objects.

## Do reports of a red house and a red sunset commit us to an object called redness?

The observations require red objects. A model containing just the house and the sunset makes both red without including any redness attribute among its objects.

[`red_objects`](../../Philosophy/Logic/Studies/Ontology.lean#L50) · [Record](../../Catalog/logics/studies/results/logic-ontology-red-objects.json)

## Suppose a thing is red exactly when it bears a redness attribute. Must the house and sunset share one?

No. Each can bear a different attribute. The proposed analysis requires attributes but leaves room for this difference. Adding uniqueness suffices to force sharing.

[`Colors.separate_attributes`](../../Philosophy/Logic/Studies/Ontology.lean#L117) · [Record](../../Catalog/logics/studies/results/logic-ontology-colors-separate-attributes.json)

## Can a language with only even numerals verify that some natural number lies strictly between six and eight by substituting a numeral?

No. Seven witnesses the objectual claim. No even numeral gives a true instance. Restoring all numerals supplies the missing witness.

[`Quantifiers.missing_seven`](../../Philosophy/Logic/Studies/Ontology.lean#L166) · [Record](../../Catalog/logics/studies/results/logic-ontology-quantifiers-missing-seven.json)

## Scope

The formalization fixes which expressions count as predicates and which count as names. It leaves open the best analysis of ordinary language and whether the theory is true.

## Sources and credit

- [SEP · Logic and Ontology](https://plato.stanford.edu/entries/logic-ontology/#FormLangOntoCommL1MeetO1O4), §4.1, Formal languages and ontological commitment. Thomas Hofweber discusses Quine’s test of commitment, the number between six and eight, and the alternative of quantifying by substitution. He credits earlier work on substitutional quantification to Ruth Marcus.
- [On What There Is](https://www.jstor.org/stable/20123117), pp. 29–32, red houses and sunsets and the test by bound variables. Quine distinguishes using a predicate from asserting a common attribute. The two models of attribute possession and the restricted stock of numerals are our constructions.

## Compare

[Positive and negative free logic](logic-free.md)
