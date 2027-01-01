# Gödel, Scott and the range of properties

[Compare the full and restricted property readings under six objections](Comparisons.md#ontological-arguments).

[Lean modules](../Philosophy/Arguments/Ontological/All.lean) · [Readings](../Catalog/arguments/ontological/readings/) · [Selected results](../Catalog/arguments/ontological/results/) · [Sources](../Catalog/arguments/ontological/sources/)

Suppose every world has a possible Godlike individual. Does it follow that **every successor** has one? Does **this world** have one? Scott’s axioms with symmetric accessibility give both answers. The unrestricted interpretation also makes every true sentence necessary. Vary the property language and those consequences come apart.

## Follow the proof

The historical starting points differ at the definition of essence. Under ordinary necessary implication, the empty property implies every property. If that is enough for an essence, requiring its necessary exemplification leads to contradiction given three further clauses and a world. See [the earlier formulation](../Catalog/arguments/ontological/readings/unpossessed-essence.json) and [Benzmüller and Woltzenlogel Paleo, §§4.1–4.3](https://christoph-benzmueller.de/papers/C55.pdf). [Scott’s formulation](../Catalog/arguments/ontological/readings/scott.json) requires the individual actually to have the essence. [Benzmüller and Scott](https://doi.org/10.1007/s00605-025-02078-x) discuss the manuscripts and other possible repairs.

In [ScottKB.lean](../Philosophy/Arguments/Ontological/ScottKB.lean) a sentence assigns a truth value to each world. A property takes an individual and a world. A box checks every immediate successor, a diamond some successor, and validity every world. The main proof uses a fixed population. Follow the declarations in `Philosophy.Arguments.Ontological.ScottKB`. The [five proofs shared with the Kant study](Foundations.md#1-scotts-clauses-and-five-shared-proofs) live in [Logic.Scott](../Philosophy/Logic/Scott.lean).

1. **Possibility.** A positive property with no possible instance would necessarily imply its own negation. A2 would make that negation positive too, contrary to A1a. Since A3 makes Godlikeness positive, some successor has a bearer. See `positive_possible` (T1) and `godlike_possible` (C).
2. **Essence.** A Godlike individual has every positive property. By A1b every property it has must be positive, since otherwise its complement would be positive. A4 preserves positivity at successors. Thus Godlikeness necessarily entails each such property. See `godlike_essence` (T2).
3. **Persistence.** Necessary existence (NE) means that every essence of the individual must have an instance at each successor. A5 makes NE positive. Applying it to Godlikeness yields `necessary_at_witness`.
4. **Return.** From a possible witness, symmetry gives an edge back. Apply persistence on that edge and then on each outgoing edge. This gives `necessary_existence` (T3). The actual claim `godlike_exists` (C2) has its own proof. No axiom of reflexivity is needed.

**Why does necessity spread?** Suppose it rains here. With all predicates available, one property of the Godlike bearer is that it rains, regardless of who the bearer is. T2 makes every Godlike successor witness inherit that property. T3 supplies such a witness at each successor. The reasoning works for any true sentence. See `modal_collapse` and [Koons’s presentation of Sobel’s argument, §2](https://robkoons.net/uploads/1/3/5/2/135276253/art_koons__sobelongodel_sontologicalproof_l.pdf#page=7).

The [Isabelle/HOL formalization](https://isa-afp.org/entries/GoedelGod.html) is an earlier benchmark. A proof using particular premises need not use a minimal set. The [selection tests](../Catalog/arguments/ontological/readings/premise-selections.json) give exact conditions within seven selectable assumptions. For example, with the full property range T3 follows even without A1b and A4. [Paths](../Philosophy/Arguments/Ontological/Paths.lean) revisits that economy with fewer properties. A complete description of a witness can do the work, but the individual predicates alone may be insufficient.

## Who can change places?

[Distinguishability](../Philosophy/Arguments/Ontological/Distinguishability.lean) holds the nonempty population, symmetry and restricted Scott postulates fixed. Every range admits G, NE, complements and intersections over fixed families. Each row has a model and proves T3. A **no** records a counterexample to the additional consequence.

| Range | Unique bearer here | Everyone has NE | Each instance claim recurs | Same bearer persists | All admitted properties rigid | Every truth necessary |
| --- | --- | --- | --- | --- | --- | --- |
| [Full](../Catalog/arguments/ontological/readings/unrestricted.json) | Yes | Yes | Yes | Yes | Yes | Yes |
| [Fixed intersections](../Catalog/arguments/ontological/readings/intersections.json) | No | No | No | No | No | No |
| [Local separation](../Catalog/arguments/ontological/readings/local-separation.json) | Yes | No | No | No | No | No |
| [Anonymous existence](../Catalog/arguments/ontological/readings/anonymous.json) | No | Yes | Yes | No | No | No |
| [Also individual parameters](../Catalog/arguments/ontological/readings/individual-parameters.json) | No | Yes | Yes | Yes | Yes | No |

Take two people and two worlds. Admit properties unchanged when we simultaneously exchange the people and the worlds. One property can pick the first person here and the second person there. The fact that **someone** has this property survives the swap. The fact that **the first person** has it changes. See [Anonymity](../Philosophy/Arguments/Ontological/Anonymity.lean), especially `flip_g`, and the result `turning_ok` in the comparison.

[Koons, §3](https://robkoons.net/uploads/1/3/5/2/135276253/art_koons__sobelongodel_sontologicalproof_l.pdf#page=9) motivates the narrower operations. The five-way comparison is a constructed test. It leaves the criterion for intrinsic properties open. The restriction is a predicate on the properties used by the axioms. Closure under every expression of a typed language would require further work. [Guarded claims](../Catalog/arguments/ontological/readings/guarded-sentences.json) and the [modal fragment](../Catalog/arguments/ontological/readings/modal-fragment.json) test particular operations.

## Try a directed frame

Let A see B and B see itself. Only B has a bearer. Every successor has one, yet A lacks one. Add A’s self-loop and T3 fails too. [Populations](../Philosophy/Arguments/Ontological/Populations.lean), `revisit_loop`, checks both settings against all compatible full-range interpretations. [Frames](../Philosophy/Arguments/Ontological/Frames.lean) shows why A5 alone cannot close the gap. Given A1–A4 it captures forward persistence, which can hold even with an unoccupied source.

[Directions](../Philosophy/Arguments/Ontological/Directions.lean) allows the range to vary. Inhabited populations yield an exact test for forced occupation of a world w. Some source must have the property that all its successors can reach w by a finite path, possibly of length zero. Check that a model exists first. The [empty-population](../Catalog/arguments/ontological/readings/empty-populations.json) and [world-separation](../Catalog/arguments/ontological/readings/world-separation.json) variants change that feasibility test.

These Lean results are conditional. The philosophical case for positivity, the relevant accessibility relation and the historical status of each repair remain open. Codex assisted with formalization, source comparison and catalog preparation. Independent human review remains open.
