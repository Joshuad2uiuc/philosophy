[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/PortRoyal.lean) · [Client tests](../../Tests/StudyPortRoyal.lean) · [Assumptions](../../Catalog/logics/studies/readings/port-royal-logic.json)

# Port-Royal logic and the extension of an idea

**Can we tell what an idea requires just by looking at the things it fits?**

An idea’s comprehension consists of its required attributes. Its extension here consists of the drawings on a page that have them all. The full page shows a plain equilateral triangle, a blue scalene triangle and a blue square. We track three attributes, having three sides, having all sides equal and being blue.

## If every triangle on a page has equal sides, does the idea of a triangle require equal sides?

No. Cover the scalene drawing and ‘triangle’ and ‘equilateral triangle’ pick out the same figure. Uncover it and the two ideas differ in extension. On the full page the only tracked attribute shared by both triangles is having three sides.

[`Drawings.hidden_difference`](../../Philosophy/Logic/Studies/PortRoyal.lean#L130) · [Record](../../Catalog/logics/studies/results/port-royal-logic-drawings-hidden-difference.json)

## If every equilateral triangle is a triangle, what follows when we reverse the terms?

On the full page, some triangle is equilateral. The scalene triangle blocks the stronger claim that all are. Remove the sole equilateral triangle and the original inclusion still holds, but the particular converse loses its witness.

[`Drawings.affirmative_limit`](../../Philosophy/Logic/Studies/PortRoyal.lean#L151) · [Record](../../Catalog/logics/studies/results/port-royal-logic-drawings-affirmative-limit.json)

## No triangle on the page is both blue and equal-sided. What can we reverse, and what can we separate?

We can reverse the whole judgment. No blue equal-sided figure is a triangle, as the blue square illustrates. Neither attribute can be ruled out separately. The scalene triangle is blue and the plain triangle has equal sides.

[`Drawings.negative_whole`](../../Philosophy/Logic/Studies/PortRoyal.lean#L168) · [Record](../../Catalog/logics/studies/results/port-royal-logic-drawings-negative-whole.json)

## Scope

This reconstruction tests inclusion and exclusion among individuals in a chosen collection. It states existence separately and leaves open how a mind forms ideas or judges them. The drawings and the test for recovering requirements are our examples.

## Sources and credit

- [SEP · Port Royal Logic](https://plato.stanford.edu/entries/port-royal-logic/#Idea), §4, Ideas, discussion of abstraction and Logic I.5–6. Alan Nelson and Jill Buroker explain how adding attributes restricts extension. They discuss the text’s references to both individuals and species and caution against identifying comprehension with Fregean sense.
- [SEP · Port Royal Logic](https://plato.stanford.edu/entries/port-royal-logic/#ReasFormMeth), §6, Reasoning and Formal Methods, discussion of distribution and conversion in Logic II.17–20. Nelson and Buroker distinguish a term’s extension on its own from its use in a particular judgment. Conversion exchanges the subject and predicate.
- [La Logique de Port-Royal, première partie](https://fr.wikisource.org/wiki/La_Logique_de_Port-Royal/Premi%C3%A8re_partie), I.5–6, abstraction from an equilateral triangle and the definitions of compréhension and étendue. Arnauld and Nicole distinguish dropping the requirement of equal sides from restricting which triangles are under discussion.
- [La Logique de Port-Royal, deuxième partie](https://fr.wikisource.org/wiki/La_Logique_de_Port-Royal/Deuxi%C3%A8me_partie), II.17, axioms II–IV, II.18, rule I, II.19, axioms V–VI, and II.20, rule III. The authors distinguish affirming a predicate with all its attributes from denying it as a whole. They give different rules for converting affirmative and negative judgments.

## Compare

[Bolzano’s deducibility under variation](bolzano-logic.md) · [Aristotelian syllogisms and Stoic alternatives](logic-ancient.md)
