[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Abstraction.lean) · [Client tests](../../Tests/StudyAbstraction.lean) · [Assumptions](../../Catalog/logics/studies/readings/frege-logic.json)

# Frege’s Basic Law V for concept extensions

**Which concepts can have extensions that are objects in their own domain?**

Basic Law V identifies extensions exactly when their concepts apply to the same objects. We test a domain of natural-number labels with finite concepts represented by lists without repeats, then ask what happens when every predicate is available.

## Do keys 0 and 4 identify the same extension when their order changes?

Yes. A binary code uses one bit per key. Reversing the rows preserves the code and lookup of 0. Replacing 0 with 8 changes both.

[`Extensions.lookup`](../../Philosophy/Logic/Studies/Abstraction.lean#L125) · [Record](../../Catalog/logics/studies/results/frege-logic-extensions-lookup.json)

## Can an extension belong to itself under Basic Law V?

Yes. Swapping two extension labels makes the extension of the singleton containing 0 a member of itself. Both assignments satisfy V and both exclude the Russell concept.

[`Extensions.self_membership`](../../Philosophy/Logic/Studies/Abstraction.lean#L155) · [Record](../../Catalog/logics/studies/results/frege-logic-extensions-self-membership.json)

## Could the same law hold if every predicate had an extension?

No. The predicate of objects that do not belong to themselves would have an extension. Testing that extension against itself gives a contradiction. Only the direction from equal extensions to agreement is needed.

[`unrestricted`](../../Philosophy/Logic/Studies/Abstraction.lean#L73) · [Record](../../Catalog/logics/studies/results/frege-logic-unrestricted.json)

## Scope

Frege’s original law includes arbitrary functions. This study treats concept extensions alone and makes no consistency claim for a predicative calculus.

## Sources and credit

- [SEP · Frege’s Logic](https://plato.stanford.edu/entries/frege-logic/#BasiLawV), §3.3.5, Basic Law V. Roy Cook explains Frege’s law for value-ranges in Grundgesetze §20 and distinguishes the modern restriction to concepts.
- [SEP · Logicism and Neologicism](https://plato.stanford.edu/entries/logicism/#RusPar), §1.2.5, Russell’s Paradox. Neil Tennant reconstructs Russell’s contradiction via the concept of non-self-membership.
- [The Consistency of Predicative Fragments of Frege’s Grundgesetze der Arithmetik](https://rkheck.frege.org/pdf/published/Originals/PredicativeBLV.pdf), Opening discussion and note 1, p. 1 of the author’s PDF. Heck states the concept version of V and examines the role of comprehension. The finite-roster restriction here is our own.

## Compare

[Russell’s class and self-membership](russell-lp.md) · [Finite Hume’s principle and the logicist program](logicism.md) · [Second-order and higher-order quantification](logic-higher-order.md)
