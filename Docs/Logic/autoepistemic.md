[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Extensions.lean) · [Client tests](../../Tests/StudyExtensions.lean) · [Assumptions](../../Catalog/logics/studies/readings/autoepistemic.json)

# Moore’s autoepistemic logic

**When can reasoning about what we believe give us grounds for believing it?**

A candidate is a set of worlds. Believing a sentence means it holds throughout that set. With the candidate fixed, we evaluate the premises at every possible world. An expansion keeps exactly the worlds where the premises hold.

## If I had an older brother I would believe I did. Given only that premise, can I conclude that I have one?

No. Supposing that belief makes the premise true even in worlds without an older brother. The only expansion keeps precisely the worlds without one.

[`brother`](../../Philosophy/Logic/Studies/Extensions.lean#L211) · [Record](../../Catalog/logics/studies/results/autoepistemic-brother.json)

## If p is not believed, infer q. If q is not believed, infer p. Can we settle on both?

No. For independent letters there are exactly two expansions. One accepts p and leaves q open. The other accepts q and leaves p open. Believing both would remove both grounds for inference.

[`competing`](../../Philosophy/Logic/Studies/Extensions.lean#L231) · [Record](../../Catalog/logics/studies/results/autoepistemic-competing.json)

## A default needs p to conclude p, provided p remains possible. Can translating the rule into a statement about belief introduce a new answer?

Yes. With no facts Reiter’s rule leaves every world open. Its translation says that believing p while allowing p implies p. Moore’s criterion admits both the original state and an additional expansion accepting p.

[`circular`](../../Philosophy/Logic/Studies/Extensions.lean#L255) · [Record](../../Catalog/logics/studies/results/autoepistemic-circular.json)

## General result

The two treatments agree when the background facts already entail all the prerequisites.

[`agree_on_given_prerequisites`](../../Philosophy/Logic/Studies/Extensions.lean#L117) · [Record](../../Catalog/logics/studies/results/autoepistemic-agree-on-given-prerequisites.json)

## Scope

This is a semantic account with all subsets available as objective propositions. We allow the empty state for inconsistency. We test Moore’s criterion and leave stronger requirements on the grounds of belief open.

## Sources and credit

- [SEP · Non-monotonic Logic](https://plato.stanford.edu/entries/logic-nonmonotonic/#AutoLogi), §3.5 Autoepistemic logic, the older brother, epistemic bootstrapping and the translation of defaults. Christian Strasser and G. Aldo Antonelli discuss Moore’s stable expansions and report Kurt Konolige’s translation. We test the translated rule under Moore’s ordinary criterion.
- [Possible-World Semantics for Autoepistemic Logic](https://www.sri.com/wp-content/uploads/2021/12/616.pdf), §§II–IV, especially pp. 7–12. Moore evaluates belief over a complete S5 structure and objective letters at a separate valuation. His two-letter example in §IV supplies the competing premises.

## Compare

[Reiter’s default logic](reiter.md) · [Dung’s abstract argumentation](dung.md)
