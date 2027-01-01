[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Tolerance.lean) · [Client tests](../../Tests/StudyTolerance.lean) · [Assumptions](../../Catalog/logics/studies/readings/strict-tolerant.json)

# Strict–tolerant consequence (ST)

**When can the conclusion of a valid inference fail as a premise for the next step?**

Strong Kleene evaluation gives each formula one of three values. ST requires true premises and accepts a true or middle conclusion. Cut uses one inference’s conclusion as a premise in a second inference, then removes that intermediate claim.

## With no truth constants, can two globally valid ST steps ever yield an invalid inference by Cut?

No. In this language ST validates exactly the classical inferences. Filling every atomic gap with false preserves definite truth and definite falsity, so any ST counterexample gives a classical one.

[`base_cut`](../../Philosophy/Logic/Studies/Tolerance.lean#L133) · [`baseST`](../../Philosophy/Logic/Studies/Tolerance.lean#L118) · [Record](../../Catalog/logics/studies/results/strict-tolerant-base-cut.json)

## At a single valuation, can both steps pass while their composite fails?

Yes. Let the signal be false and a second reading undecided. Their disjunction passes as a conclusion from no premises. As a premise it falls short of strict truth, so the step to the signal passes too. The signal itself fails as a conclusion from no premises.

[`Switch.local_switch`](../../Philosophy/Logic/Studies/Tolerance.lean#L285) · [`local_failure`](../../Philosophy/Logic/Studies/Tolerance.lean#L139) · [Record](../../Catalog/logics/studies/results/strict-tolerant-switch-local-switch.json)

## What if the second reading stays at the middle value while the signal varies?

Both steps now hold at every allowed valuation. The disjunction is never false and becomes strictly true precisely when the signal is true. Cut still fails when the signal is false. Using K3 standards throughout blocks the first step. Using LP standards throughout blocks the second.

[`Switch.masked_cut`](../../Philosophy/Logic/Studies/Tolerance.lean#L295) · [`strict_k3`](../../Philosophy/Logic/Studies/Tolerance.lean#L58) · [`tolerant_lp`](../../Philosophy/Logic/Studies/Tolerance.lean#L85) · [Record](../../Catalog/logics/studies/results/strict-tolerant-switch-masked-cut.json)

## Scope

The language uses negation, conjunction and disjunction with one conclusion. A test at one valuation differs from validity over all valuations. In the last case a designated symbol has a fixed middle value. There is no truth predicate.

## Sources and credit

- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#InfeManyValu), §5.2, Inferential many-valuedness, schema 2. João Marcos, Adam Přenosil and Paul Egré trace the dual of Malinowski’s pattern to Frankowski and explain the strict and tolerant standards used by Cobreros and colleagues.
- [Inferences and Metainferences in ST](https://doi.org/10.1007/s10992-020-09560-x), §1, pp. 1058–1061 and §2.2, Definition 2. The authors distinguish the constant-free language from one with fixed truth values, including a middle constant. The signal example is our construction.
- [Inferential Constants](https://philarchive.org/archive/FIOICA-2), §2 and the discussion of local Cut after Lemma 7. The authors use a middle valuation to invalidate Cut locally. We characterize failure for a shared set of premises and a single conclusion.

## Compare

[Tolerant–strict consequence (TS)](tolerant-strict.md) · [Strong Kleene logic and its neighbors](logic-manyvalued.md)
