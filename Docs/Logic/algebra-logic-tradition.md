[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Relations.lean) · [Client tests](../../Tests/StudyRelations.lean) · [Assumptions](../../Catalog/logics/studies/readings/algebra-logic-tradition.json)

# The calculus of binary relations

**When can several routes be combined, reversed or limited by a rule about their endpoints?**

A relation is a set of ordered pairs. Composition joins two legs at a shared stop. A bus connects North to Red and Blue, and South to Red. Red has a train to Port and Blue has a ferry to Port.

## How do we trace the journey from South to Port backwards?

Trace the train back from Port to Red, then the bus back to South. Reversing each leg while retaining the original order fails because no bus arrives at Port.

[`return_route`](../../Philosophy/Logic/Studies/Relations.lean#L137) · [Record](../../Catalog/logics/studies/results/algebra-logic-tradition-return-route.json)

## North can reach Port by train and by ferry after a bus ride. Can a rider choose between both at the same transfer stop?

No. The train leaves from Red and the ferry from Blue. Composition preserves intersections for every pair of onward services exactly when each starting point has at most one first stop.

[`separate_hubs`](../../Philosophy/Logic/Studies/Relations.lean#L147) · [Record](../../Catalog/logics/studies/results/algebra-logic-tradition-separate-hubs.json)

## If only trips from North to Port are approved, which onward services can run without admitting an unapproved journey?

The ferry alone is the largest safe choice. Only North feeds Blue. Running the train would also let South reach Port through Red.

[`service_limit`](../../Philosophy/Logic/Studies/Relations.lean#L159) · [Record](../../Catalog/logics/studies/results/algebra-logic-tradition-service-limit.json)

## Scope

These are semantic proofs about concrete relations. They leave open which laws can be derived from any proposed set of abstract axioms.

## Sources and credit

- [SEP · The Algebra of Logic Tradition](https://plato.stanford.edu/entries/algebra-logic-tradition/#DeMorPeiRelQuaAlgLog), §6, De Morgan and Peirce on relations and quantifiers. Stanley Burris and Javier Legris describe De Morgan’s composition and converse and Peirce’s use of Boolean operations on sets of pairs.
- [SEP · The Algebra of Logic Tradition](https://plato.stanford.edu/entries/algebra-logic-tradition/#TarRevAlgLog), §11, Tarski and the Revival of Algebraic Logic. Burris and Legris explain Tarski’s shift from reasoning about individuals to equations between relations.
- [Brief Description of the Algebra of Relatives](https://www.depts.ttu.edu/pragmaticism/collections/works/csp_ms/P00220.pdf), pp. 3–4, external multiplication, converse and elementary formulas. Peirce reverses the order of the factors when taking the converse of a product. We use the Boolean case.
- [On the Calculus of Relations](https://www.cl.cam.ac.uk/teaching/1617/DatabasesA/Tarski_1941.pdf), pp. 75–76, clauses 6–12, and p. 80, XVI. The interpretation of the operators and the test for a forbidden triangle follow Tarski. The route diagram and service problem are our applications.

## Compare

[Algebraic propositional logic](logic-algebraic-propositional.md) · [Peirce’s Alpha existential graphs](peirce-logic.md)
