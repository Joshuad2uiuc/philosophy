# Turing · Undecidability and the halting problem

Can a halting tester answer some questions correctly without ever giving a wrong answer?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Halting/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Halting/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Halting/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Halting.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A verdict for every machine](readings/original.json) | No test program in this language can halt on every valid query and correctly signal whether the given program halts on the given input. A nonzero value in register 0 signals yes and zero signals no. | [`no_decider`](results/original-no-decider.json) |
| [Correctness whenever an answer arrives](readings/contrast.json) | Every answer the cautious tester returns is correct. It returns an answer for every input to the program that does nothing. | [`partial_witness`](results/contrast-partial-witness.json) |

## Alternative assumptions

* [Can an honest partial halting tester confine its abstentions to finitely many self-queries?](readings/alternatives.json)
* [Can an honest halting tester miss two programs that disagree about halting on the same control input?](readings/boundary.json)

## Related arguments

Why would a machine copying a diagonal digit wait forever when another machine could print that very digit?

* [Strict · Can a list of productive descriptions containing every productive description admit its own copier?](readings/exchange-strict.json)
* [Outputs · Does coverage of productive outputs force the same deadlock?](readings/exchange-outputs.json)
* [Opposite · Can a productive reversed diagonal appear even as an identical stream?](readings/exchange-opposite.json)
* [Prefix · Does reversal still refute coverage when finite producers are allowed?](readings/exchange-prefix.json)
* [Short · Must the copier still be missing as a description?](readings/exchange-short.json)
* [Equations · Does matching every required digit alone rule out listing the copier?](readings/exchange-equations.json)
* [Test · What verdict is forced for a copier when all approvals are correct?](readings/exchange-test.json)
* [Boot · Can an honest register tester answer all productivity questions for this family?](readings/exchange-boot.json)

## Comparing interpretations

When can the test for ever printing zero supply a correct verdict on printing infinitely many zeroes?

Mask k hides exactly the first k zeroes. Its honest answer is yes if a further zero occurs, no if none occurs, or absent for a partial test. A marker must actually be printed in finite time on receiving a no. A claimed decision through the outer test requires an available exact outer answer and the indicated translation to be justified by the stated information. The main standard permits fair interleaving. Never treat a missing return as a negative verdict.

| Case | Claim to test | [Turing’s serial order](readings/comparison-turings-serial-order.json) | [Two interleaved searches](readings/comparison-two-interleaved-searches.json) | [Fair interleaving](readings/comparison-fair-interleaving.json) |
| --- | --- | --- | --- | --- |
| The source prints no zeroes. Mask 0 answers no. | The constructed search prints a marker. | [yes](results/comparison-turings-serial-order-rows.json) | [yes](results/comparison-two-interleaved-searches-rows.json) | [yes](results/comparison-fair-interleaving-rows.json) |
| The source prints exactly two zeroes. All masked tests are exact and total. | The constructed search prints a marker. | [yes](results/comparison-turings-serial-order-rows.json) | [yes](results/comparison-two-interleaved-searches-rows.json) | [yes](results/comparison-fair-interleaving-rows.json) |
| The source prints infinitely many zeroes. Every masked answer is honest, though some may be absent. | The search eventually prints a marker. | [no](results/comparison-turings-serial-order-rows.json) | [no](results/comparison-two-interleaved-searches-rows.json) | [no](results/comparison-fair-interleaving-rows.json) |
| The source prints exactly two zeroes. Mask 0 never returns and all later masked tests are exact and total. | The search prints a marker. | [no](results/comparison-turings-serial-order-missed.json) | [yes](results/comparison-two-interleaved-searches-missed.json) | [yes](results/comparison-fair-interleaving-revision.json) |
| The source prints two zeroes. Only masks 0 and 1 return, each affirmatively. | An exact outer negative on the marker program warrants classifying the source as infinite. | [no](results/comparison-turings-serial-order-rows.json) | [no](results/comparison-two-interleaved-searches-rows.json) | [no](results/comparison-fair-interleaving-rows.json) |
| The family of masked tests is total and exact for arbitrary sources. The exact outer call on the compiled marker program is available. | Inverting that outer verdict yields a correct decision on infinite zero output. | [yes](results/comparison-turings-serial-order-rows.json) | [yes](results/comparison-two-interleaved-searches-rows.json) | [yes](results/comparison-fair-interleaving-rows.json) |
| Masked tests are total and exact for the given source. Testing the resulting program itself is unavailable. | The proposed two-call construction still supplies a completed verdict for every such source. | [no](results/comparison-turings-serial-order-rows.json) | [no](results/comparison-two-interleaved-searches-rows.json) | [no](results/comparison-fair-interleaving-rows.json) |
| The source prints exactly two zeroes. Only mask 0 is unanswered. All later masked tests and the outer call are exact and total. | Inverting the outer call correctly classifies this source as finite in zeroes. | [no](results/comparison-turings-serial-order-missed.json) | [yes](results/comparison-two-interleaved-searches-missed.json) | [yes](results/comparison-fair-interleaving-revision.json) |

## Revisiting the inference

**Common ground** — A trigger must actually be attainable in finite time. A witness for either numeral settles its digit under the stated soundness assumptions.

**Assumption under review** — Drop the assumption that the desired output is just one marker anywhere. Compare ranks of output with indices of certificate searches for one rank.

| Case | Claim to test | [Serial at every rank](readings/revision-serial-at-every-rank.json) | [Local fair search](readings/revision-local-fair-search.json) | [Ordered output](readings/revision-ordered-output.json) |
| --- | --- | --- | --- | --- |
| At rank zero the first search for a certificate never returns but a second produces a correct zero. At rank one the first search produces a one. All returns are sound and unambiguous. | Permit a construction by fair search within each rank to print through the second digit in order. | [no](results/revision-serial-at-every-rank-serial-test.json) | [yes](results/revision-local-fair-search-one.json) | [yes](results/revision-ordered-output-test.json) |
| At rank zero no branch ever certifies any numeral. At rank one the same first search produces a one. No separate means of determining digits is supplied. | Permit that construction to print through the second digit in order. | [no](results/revision-serial-at-every-rank-serial-test.json) | [yes](results/revision-local-fair-search-one.json) | [no](results/revision-ordered-output-test.json) |

[Proposed reading](readings/reconsideration.json) — Permit search attempts to run out of order while preserving the order of actual digit production.

A silent attempt need not block the second digit. A completely uncertified first digit still does.

**Limit** — Traces specify finite availability under a numeral guarantee. No conversion algorithm is constructed.

**Proofs** — [`ready`](results/reconsideration-ready.json) · [`returned`](results/reconsideration-returned.json)

## Sources

* [Alan M. Turing, On Computable Numbers, with an Application to the Entscheidungsproblem (1936–37)](../../sources/alan-m-turing-on-computable-numbers-with-an-application-to-the-entscheidungsproblem.json)
* [Alonzo Church and J. B. Rosser, Some Properties of Conversion (1936)](../../sources/alonzo-church-and-j-b-rosser-some-properties-of-conversion-1936.json)
* [Antti Valmari, Asymptotic Proportion of Hard Instances of the Halting Problem (2014)](../../sources/antti-valmari-asymptotic-proportion-of-hard-instances-of-the-halting-problem-2014.json)
* [Joel David Hamkins and Theodor Nenu, Did Turing Prove the Undecidability of the Halting Problem?](../../sources/joel-david-hamkins-and-theodor-nenu-did-turing-prove-the-undecidability-of-the.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
