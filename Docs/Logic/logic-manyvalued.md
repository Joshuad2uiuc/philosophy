[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Degrees.lean) · [Client tests](../../Tests/StudyDegrees.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-manyvalued.json)

# Strong Kleene logic and its neighbors

**When does an undefined test leave a conclusion open?**

K3 restricts four-valued evidence to true only, false only and neither. Only true counts as designated. The formulas use negation, conjunction and disjunction, with one conclusion at a time.

## Can a filter reject a record whose test never returns?

Yes. Absence from the index makes the conjunction false. If the record is indexed, the conjunction remains undefined. Even “passes or fails” can lack a designated value.

[`Partial.filter`](../../Philosophy/Logic/Studies/Degrees.lean#L89) · [Record](../../Catalog/logics/studies/results/logic-manyvalued-partial-filter.json)

## Do “smoke” and “no smoke or siren” imply that the siren sounds?

Yes in K3. LP and FDE allow conflicting smoke reports to support both premises while the siren stays silent.

[`Alarm.siren_required`](../../Philosophy/Logic/Studies/Degrees.lean#L107) · [Record](../../Catalog/logics/studies/results/logic-manyvalued-alarm-siren-required.json)

## Does an inconclusive test imply itself?

The K3 material conditional remains undefined at the gap. In each of the three fuzzy systems the residual conditional has degree one when both sides have the same grade, including one half.

[`Fuzzy.self_conditionals`](../../Philosophy/Logic/Studies/Degrees.lean#L194) · [Record](../../Catalog/logics/studies/results/logic-manyvalued-fuzzy-self-conditionals.json)

## Scope

The partial computations illustrate the semantics. Lean does not decide whether an arbitrary program halts.

## Sources and credit

- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#TwoThreTrutValuGapsGlut), §2.2, From two to three truth values. João Marcos, Adam Přenosil and Paul Egré give the strong Kleene tables and explain how Kleene’s undefined result and Priest’s glut support different consequence relations.
- [The lattice of super-Belnap logics](https://arxiv.org/pdf/2111.09818#page=11), Figure 1 and discussion on p. 11. Přenosil obtains K3 and LP from the Belnap–Dunn matrix by dropping different values.

## Compare

[Kleene’s logic of order (KO)](kleene-order.md) · [A disputed catalogue entry](catalogue-fde.md) · [Which depot has the parcel?](parcel-lp.md) · [Two questions about a parcel](parcel.md) · [Bochvar’s weak Kleene logic (B₃)](bochvar.md) · [Paraconsistent weak Kleene logic (PWK)](pwk.md) · [Strict–tolerant consequence (ST)](strict-tolerant.md) · [Tolerant–strict consequence (TS)](tolerant-strict.md)
