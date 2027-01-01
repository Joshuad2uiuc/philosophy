[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Modal.lean) · [Client tests](../../Tests/StudyModal.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-hybrid.json)

# Hybrid logic with names and a binder

**What can we express by naming the world where a modal step began or ended?**

A nominal holds at exactly its named world. The operator @ evaluates a claim at that world. The binder ↓ names the current world for use inside its scope.

## If i can reach j and p holds at j, what follows at i?

The claim ◇p holds at i. The name j picks out the very successor that witnesses the possibility, even when the premises are evaluated elsewhere.

[`named_step`](../../Philosophy/Logic/Studies/Modal.lean#L130) · [Record](../../Catalog/logics/studies/results/logic-hybrid-named-step.json)

## When can □p at the named destination j guarantee that i can reach j with p true there?

For all choices of names and propositions this works exactly when every destination has a self-loop. At a dead end even a box around a contradiction holds, so the inference can fail.

[`destination_iff`](../../Philosophy/Logic/Studies/Modal.lean#L138) · [Record](../../Catalog/logics/studies/results/logic-hybrid-destination-iff.json)

## Can an ordinary modal formula define the absence of self-loops?

No. Every ordinary formula valid on a two-world cycle is valid on a one-world loop, as copying the loop's valuation to both worlds shows. The formula ↓i□¬i holds throughout the cycle and fails on the loop.

[`hybrid_separation`](../../Philosophy/Logic/Studies/Modal.lean#L195) · [Record](../../Catalog/logics/studies/results/logic-hybrid-hybrid-separation.json)

## Scope

The comparison language has propositional letters, negation, conjunction, box and diamond. The separation concerns validity on frames and makes no claim about quantified hybrid logics.

## Sources and credit

- [SEP · Hybrid Logic](https://plato.stanford.edu/entries/logic-hybrid/#ForSem), §2, Formal semantics. Torben Braüner gives the semantics of names, @ and ↓ and the irreflexivity example in the tradition of Arthur Prior.
- [Repairing the Interpolation Theorem in Quantified Modal Logic](https://carlosareces.github.io/content/papers/files/apal03.pdf), §2, pp. 5–6 of the preprint. The authors express a named edge by @i◇j. We use the propositional fragment of their construction.

## Compare

[Normal modal logic from K to S5](logic-modal.md) · [Quantified modal logic and the Barcan formulas](quantified-modal.md)
