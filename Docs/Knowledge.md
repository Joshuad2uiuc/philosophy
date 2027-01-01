# When a justified true belief gets there by luck

Smith has two reasons to believe someone in his office owns a Ford. He knows that Jones works there and owns one. He also thinks Brown works there and owns one. Brown works there but owns no Ford. **Can Smith lose knowledge by relying on an extra, mistaken reason?**

That question comes from [Goldman’s presentation of Lehrer’s example, pp. 367–369](https://joelvelasco.net/teaching/4330/goldman67-causaltheory.pdf#page=12). To see why it matters, start with the case where Smith has just one reason. Each study returns to an earlier example to see what its proposed correction explains. The characters recur in different stories, so facts such as who owns a car change from case to case.

[Lean modules](../Philosophy/Epistemology/Knowledge/) · [Readings and assumptions](../Catalog/epistemology/knowledge/readings/) · [Checked results](../Catalog/epistemology/knowledge/results/)

## Gettier’s three cities

In [Gettier’s Case II, pp. 122–123](https://courses.grainger.illinois.edu/PHYS419/sp2021/Gettier.pdf#page=2), Jones has a history of owning Fords and offers Smith a ride in one. Smith concludes that Jones owns a Ford. He draws three further conclusions, each of the form *Jones owns a Ford or Brown is in this city*. He chooses Boston, Barcelona and Brest-Litovsk without knowing Brown’s whereabouts.

Jones rented the car and owns no other Ford. Brown happens to be in Barcelona. Exactly one of the three conclusions is a **justified true belief** (JTB). Its truth comes from the very part for which Smith lacks evidence. [Gettier.lean](../Philosophy/Epistemology/Knowledge/Gettier.lean) proves this in `Gettier.only_barcelona` and `Gettier.case_ii`.

Where does the denial of knowledge enter? [Two steps](../Catalog/epistemology/knowledge/readings/knowledge-verdict.json) keep that question open.

1. Grant Gettier’s verdict that Smith lacks knowledge here. Any proposed criterion that agrees with that verdict must reject JTB as sufficient. This conditional result is `Gettier.insufficient`.
2. Try a reason for the verdict. For justification, check the ordinary situations matching the observations. For knowledge, check **all** matching situations. In another rental with exactly the same cues, Brown could be in Boston. The Barcelona disjunction would then be false. This gives `Gettier.same_evidence`. The [earlier comparison](../Catalog/arguments/gettier/README.md) shows how narrowing the alternatives changes the outcome.

## Clark’s chain of reasons

[Clark, reprint pp. 447–448](https://fenix.letras.ulisboa.pt/downloadFile/281582350893384/M.%20Clark%2C%20Knowledge%20and%20grounds.pdf#page=2), asks whether Smith’s actual grounds are true. Checking the immediate premise already catches Gettier’s rental. The next example tests how far back to go.

Brown tells Smith that Jones has always owned a Ford. Smith trusts Brown and takes the history as grounds for believing Jones owns one now. Brown is usually reliable. Suppose he confused Jones with somebody else. The history is false, though Jones just bought a Ford. Now suppose instead that Brown invented a story that happens to be accurate. The history is true, yet Smith is wrong to think Brown knows it.

[Clark.lean](../Philosophy/Epistemology/Knowledge/Clark.lean) compares two additions to JTB. The first requires a true immediate ground. The second requires truth throughout the chain Smith used. Each row keeps Smith’s acceptance, favorable recollection and appreciation of the evidence fixed.

| Testimony about Jones | JTB | JTB plus true history | JTB plus full chain |
| --- | --- | --- | --- |
| [Confusion followed by a lucky purchase](../Catalog/epistemology/knowledge/results/confusion.json) | Yes | No | No |
| [Invention that happens to be accurate](../Catalog/epistemology/knowledge/results/invention.json) | Yes | Yes | No |
| [An informed report with the same true history](../Catalog/epistemology/knowledge/results/informed.json) | Yes | Yes | Yes |
| [An informed report followed by a sale](../Catalog/epistemology/knowledge/results/sale.json) | No | No | No |

The first two rows are Clark’s. The third is a positive check. The same story reaches Smith from an informed speaker. The fourth changes only present ownership from the third row. Every ground remains true, but the conclusion is false. A history of ownership supports continued ownership without entailing it.

**What belongs on the list?** Count just the occurrence of the report, Brown’s usual reliability and Smith’s favorable recollection, as a literal reading of replies (3), (5) and (7) might suggest. [Both problematic cases pass](../Catalog/epistemology/knowledge/results/literal-replies.json). Clark’s preceding discussion and question (4) motivate including the history itself and Smith’s assumption that Brown knows it. The [expanded reading](../Catalog/epistemology/knowledge/readings/testimony.json) represents this last assumption by an informed source and a true history. It leaves the analysis of Brown’s own knowledge open.

**Can justification drop out?** After condition (iv′), Clark asks about someone who misses the force of good grounds. Withhold just that appreciation from the informed case. [The two standards diverge](../Catalog/epistemology/knowledge/results/appreciation.json). Evidential support suffices on one reading. The reflective reading requires Smith to appreciate the evidence as well.

**What carries over to deduction?** The [existing reconstruction](../Philosophy/Arguments/Gettier/Reconstruction.lean) records accepted steps and their warrant. `Gettier.from_route_iff` preserves its JTB test. `Clark.revised_infer_iff` lists the premises of an inference back to the starting claim and recovers JTB together with truth of all prior lemmas. Given justified acceptance of the premise and actual adoption of the entailed conclusion, [truth of those lemmas suffices](../Catalog/epistemology/knowledge/results/adopted.json). The sale explains why that shortcut cannot cover the testimony case.

## Goldman’s letter and the office

Return to Barcelona. [Goldman, pp. 357–358](https://joelvelasco.net/teaching/4330/goldman67-causaltheory.pdf#page=2), asks what would change if Smith had reached his conclusion by reading a letter from Brown postmarked in Barcelona. The fact that makes the conclusion true could now help explain why Smith believes it. In the [original rental](../Catalog/epistemology/knowledge/results/original-ride.json), the connection is missing. A theory requiring that connection can therefore supply the denial of knowledge left open in Gettier’s argument.

[Goldman.lean](../Philosophy/Epistemology/Knowledge/Goldman.lean) permits just two routes here. With Jones still a nonowner, the ride cannot make the connection. [The letter succeeds exactly when](../Catalog/epistemology/knowledge/results/letter.json) it really transmits the fact of Brown’s location, the inference is warranted and Smith relies on it. Leave a genuine letter unused and the original difficulty remains. Our [additional tests](../Catalog/epistemology/knowledge/results/apparent-letter.json) separate the other two conditions. A convincing counterfeit can support a true belief by luck. A genuine source can also reach Smith without warranting his inference.

Now return to the office. [Goldman’s Figure 5, p. 369](https://joelvelasco.net/teaching/4330/goldman67-causaltheory.pdf#page=14), pairs ownership and employment for the **same** person. Either pair would suffice for the conclusion if true. Both inferences have prima facie warrant in this model. Only the Jones pair is true.

- **Every ground** checks JTB and the truth of each chain Smith uses. This is Goldman’s application of Clark to multiple routes.
- **One full chain** asks whether any used, warranted chain passes Clark’s revision. This is our alternative interpretation of the grounds needed for knowledge.
- **Connection** asks whether a true premise reaches Smith from its source along a warranted route he actually uses. Here the two facts about Jones must each reach him from their sources.

| Routes Smith uses | Every ground | One full chain | Connection |
| --- | --- | --- | --- |
| Jones alone, both facts transmitted | Yes | Yes | Yes |
| [Jones and Brown, both Jones facts transmitted](../Catalog/epistemology/knowledge/results/office-two.json) | No | Yes | Yes |
| [Jones alone, ownership report true by luck](../Catalog/epistemology/knowledge/results/office-source.json) | Yes | Yes | No |
| Brown alone | No | No | No |

The second row is the [office objection](../Catalog/epistemology/knowledge/readings/office.json). Goldman’s verdict survives the extra mistake. Changing *every* to *one* also recovers that verdict. The third row tests the difference. Keep every claim Smith relies on true, but sever the link between Jones’s ownership and Smith’s report of it. The weaker requirement on grounds still passes.

[The exact agreement result](../Catalog/epistemology/knowledge/results/office-agreement.json) covers all choices of use and sources in this office. The one-chain and connection tests agree exactly when, **if Smith uses the Jones route, both Jones facts reach him from their sources**. If he leaves Jones out, both tests reject the belief. A [further test](../Tests/Knowledge.lean) lets Smith receive accurate information about Jones’s ownership and Brown’s employment. He cannot assemble a connection by borrowing the employment evidence from the other employee.

The [general comparison](../Catalog/epistemology/knowledge/readings/multiple-grounds.json) counts the belief as justified if at least one used route has warrant. The universal test checks truth on all used routes. Lean checks the logical step on each path. Which sources actually transmitted the facts is an input. The results concern these inferences and leave open a general theory of causation, memory and knowledge.

## Replay the choices

[Choices](../Philosophy/Epistemology/Knowledge/Choices.lean) checks four questions against every setting of the letter and office examples. The answers, in order, are JTB, truth of all used grounds, at least one warranted true chain, and a warranted connection from a fact. The no-use case fails even JTB because Smith has adopted neither inference. The additional examples of a counterfeit and an unused report are controls.

Run `lake env lean --run Tools/StudyTables.lean` after building. The four inputs to `letter` are use of the ride, genuine transmission from Brown, warrant for the letter and actual reliance on it. The inputs to `office` are use of Jones, use of Brown, transmission of the Jones ownership report and transmission of the Jones employment report. The same command exports the [six histories](Agency.md) with the matching paths at both levels.

## Sources and credit

The [catalog](../Catalog/epistemology/knowledge/) records passages and interpretive choices for the modules under `Philosophy.Epistemology.Knowledge`. Gettier, Clark and Goldman were consulted directly. The [Lehrer attribution](https://doi.org/10.1093/analys/25.5.168) is indirect through Goldman, p. 357 n. 1 and pp. 367–369. The names and arrangement of the office case follow Goldman.

The formal work builds directly on this library’s [Gettier study](../Catalog/arguments/gettier/README.md), including its distinction between possessing and using a report. [PhilLib’s independent Lean treatment](https://github.com/Flamel-NW/PhilLib/blob/115eebf6c836bfc5cc70ddfda61039d7188f6ae9/PhilLib/Epistemology/FalseLemmas.lean#L238-L320) also distinguishes the steps Smith accepts from other entailments and varies the relevant alternatives. [Chenwei Shi’s abstract](https://doi.org/10.1093/logcom/exaa057) identifies a further formal precedent concerning well-founded chains of true grounds. Our finite lists assume a supplied endpoint. No equivalence with Shi’s argumentation semantics or PhilLib is claimed.

OpenAI Codex agents prepared these reconstructions, Lean proofs, source comparisons, catalog records and documentation. Independent human review of the readings and their fit to the proofs remains open.
