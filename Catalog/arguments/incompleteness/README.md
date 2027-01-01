# Gödel · Incompleteness

Which properties of a theory’s own account of proof prevent it from proving its consistency sentence?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Incompleteness/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Incompleteness/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Incompleteness/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Incompleteness.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [An unprovable formula](readings/original.json) | The system cannot prove its own consistency sentence if and only if it is consistent, meaning that it cannot prove falsity. | [`second`](results/original-second.json) |
| [A Rosser proof test](readings/contrast.json) | If A is a theorem, so is □A, and conversely. The system proves □(A → B) → (□A → □B). For every A there is a sentence G provably equivalent to (□G → A). The system proves its consistency sentence ¬□⊥, yet fails to prove □A → □□A for some A. | [`Tests.omit_h3`](results/contrast-tests-omit-h3.json) |

## Alternative assumptions

* [Does preventing both a proof and its opposite require proving a consistency sentence?](readings/alternatives.json)
* [Can split majorities defeat the consistency argument even if the vote respects negation?](readings/boundary.json)

## Related arguments

Does a truth predicate for the lower theory give a proof of consistency there?

* [Base · No proof of C.](readings/exchange-base.json)
* [Higher · The higher level proves C.](readings/exchange-higher.json)
* [Self · Can the higher level prove Ck?](readings/exchange-self.json)
* [Method · Prove B(A) → A at level k.](readings/exchange-method.json)
* [Alone · Do disquotation and external reflection establish B(⊥) → T(⊥)?](readings/exchange-alone.json)
* [Limit · All individual lower proof-to-truth implications hold at the limit.](readings/exchange-limit.json)

## Comparing interpretations

Which purported proofs of consistency supply the achievement that Gödel's final inference rules out?

A yes counts the supplied evidence as establishing consistency in the theory in the sense needed in step 5, namely deriving the single internal universal statement that every code passes its check. Check n says that n is no derivation of falsity. Compare hypothetical certificates before imposing external consistency. A no leaves a gap. Only then return to the exclusion for a consistent theory satisfying the fixed-point and derivability assumptions.

| Case | Claim to test | [Single sentence](readings/comparison-single-sentence.json) | [Verified series](readings/comparison-verified-series.json) | [Every numeral](readings/comparison-every-numeral.json) |
| --- | --- | --- | --- | --- |
| The theory derives the universal closure of its check. | Consistency has been proved. | [yes](results/comparison-single-sentence-direct.json) | [yes](results/comparison-verified-series-direct.json) | [yes](results/comparison-every-numeral-direct.json) |
| For a given numeral bound every smaller check has a proof. No exhaustiveness is granted. | Consistency has been proved. | [no](results/comparison-single-sentence-bounded.json) | [no](results/comparison-verified-series-bounded.json) | [no](results/comparison-every-numeral-bounded.json) |
| Every ordinary numeral check has a separate proof. No verification of a selector is supplied. | Consistency has been proved. | [no](results/comparison-single-sentence-ordinary-only.json) | [no](results/comparison-verified-series-ordinary-only.json) | [yes](results/comparison-every-numeral-ordinary-only.json) |
| One effective selector with a verification in the theory that it supplies a proof of each check. | Consistency has been proved. | [no](results/comparison-single-sentence-selector.json) | [yes](results/comparison-verified-series-selector.json) | [yes](results/comparison-every-numeral-selector.json) |
| As in selector, with the further internal universal implication from those proof certificates to the corresponding checks. | Consistency has been proved. | [yes](results/comparison-single-sentence-sound.json) | [yes](results/comparison-verified-series-sound.json) | [yes](results/comparison-every-numeral-sound.json) |
| As in selector. Only external passage from each individual proof certificate to an instance is granted. | Consistency has been proved. | [no](results/comparison-single-sentence-selector.json) | [yes](results/comparison-verified-series-selector.json) | [yes](results/comparison-every-numeral-selector.json) |
| For an explicit numeral cutoff the theory proves the checks below it and proves universally that all codes at or above it pass. | Consistency has been proved. | [yes](results/comparison-single-sentence-split.json) | [yes](results/comparison-verified-series-split.json) | [yes](results/comparison-every-numeral-split.json) |

## Revisiting the inference

**Common ground** — The final inference needs the original universal denial of a proof of falsity.

**Assumption under review** — The checks in a proposed proof use the original internal provability predicate.

| Case | Claim to test | [Single sentence](readings/revision-single-sentence.json) | [Verified series](readings/revision-verified-series.json) | [Preserved failure](readings/revision-preserved-failure.json) |
| --- | --- | --- | --- | --- |
| A universal denial has been proved for a different proof presentation. The theory verifies that existential provability of falsity in either presentation entails it in the other. | The submitted proof suffices for the original universal denial. | [yes](results/revision-single-sentence-inherited.json) | [yes](results/revision-verified-series-inherited.json) | [yes](results/revision-preserved-failure-recoded.json) |
| A universal denial has been proved for a check that ignores any proof already met by a proof of the opposite with an equal or smaller number. Agreement of the two checks is granted on ordinary numerals only. | The submitted proof suffices for the original universal denial. | [yes](results/revision-single-sentence-blocked.json) | [yes](results/revision-verified-series-blocked.json) | [no](results/revision-preserved-failure-blocked.json) |

[Proposed reading](readings/reconsideration.json) — Track which proof predicate a denial concerns and justify transport of possible failures.

Changing numbering can preserve the inference. Filtering away defeated proofs can break it even with ordinary agreement.

**Limit** — A stagewise relation models transfer. It neither arithmetizes the translation nor establishes its provability in PA.

**Proofs** — [`original`](results/reconsideration-original.json) · [`same`](results/reconsideration-same.json)

## Sources

* [Alfred Tarski, The Semantic Conception of Truth and the Foundations of Semantics, 1944](../../sources/alfred-tarski-the-semantic-conception-of-truth-and-the-foundations-of-semantics-1944-2.json)
* [Bartosz Wcisło and Mateusz Łełyk, Notes on Bounded Induction for the Compositional Truth Predicate](../../sources/bartosz-wciso-and-mateusz-leyk-notes-on-bounded-induction-for-the-compositional.json)
* [Elijah Gadsby, Properties of Selector Proofs](../../sources/elijah-gadsby-properties-of-selector-proofs.json)
* [Kurt Gödel, Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I, 1931](../../sources/kurt-godel-uber-formal-unentscheidbare-satze-der-principia-mathematica-und-2.json)
* [Sergei Artemov, Serial Properties, Selector Proofs, and the Provability of Consistency](../../sources/sergei-artemov-serial-properties-selector-proofs-and-the-provability-of-consistency.json)
* [Taishi Kurahashi, Refinements of Provability and Consistency Principles for the Second Incompleteness Theorem, 2025](../../sources/taishi-kurahashi-refinements-of-provability-and-consistency-principles-for-the.json)
* [Taishi Kurahashi, Rosser Provability and the Second Incompleteness Theorem, 2019](../../sources/taishi-kurahashi-rosser-provability-and-the-second-incompleteness-theorem-2019.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
