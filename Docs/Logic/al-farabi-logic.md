[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Syllogisms.lean) · [Client tests](../../Tests/StudySyllogisms.lean) · [Assumptions](../../Catalog/logics/studies/readings/al-farabi-logic.json)

# Al-Fārābī on the reach of a syllogism

**When does the middle term of a syllogism actually connect the other two terms?**

Terms pick out individuals. We compare “every B” with and without a requirement that some B exists. For a separate modal problem we distinguish current Bs from those who could be Bs.

## If every B is an A and every B is a C, must some C be an A?

Yes if there is a B. One such individual witnesses both descriptions. For this inference to work across all choices of A and C, that existence requirement is exact. If B is empty, even two disjoint, nonempty classes can satisfy both inclusions.

[`Farabi.darapti_iff`](../../Philosophy/Logic/Studies/Syllogisms.lean#L49) · [`Farabi.convert_affirmative`](../../Philosophy/Logic/Studies/Syllogisms.lean#L38) · [`Farabi.darapti`](../../Philosophy/Logic/Studies/Syllogisms.lean#L42) · [`Farabi.empty_middle`](../../Philosophy/Logic/Studies/Syllogisms.lean#L58) · [Record](../../Catalog/logics/studies/results/al-farabi-logic-farabi-darapti-iff.json)

## Every trainee could pilot a plane. Every current pilot could teach. Must each trainee be able to teach?

That conclusion can fail. In a two-person example, the trainee could pilot but cannot teach. The other person is the only current pilot and could teach. The rule about current pilots never reaches the trainee.

[`Farabi.trainee`](../../Philosophy/Logic/Studies/Syllogisms.lean#L98) · [Record](../../Catalog/logics/studies/results/al-farabi-logic-farabi-trainee.json)

## Who must the rule about teaching cover for this inference to work in general?

Its range must include everyone who could pilot. Assuming a nonempty range, that condition is necessary and sufficient for the inference to work for any trainee group and any final property. Extending the rule to current and possible pilots supplies it.

[`Farabi.barbara_iff`](../../Philosophy/Logic/Studies/Syllogisms.lean#L78) · [`Farabi.widened_barbara`](../../Philosophy/Logic/Studies/Syllogisms.lean#L90) · [Record](../../Catalog/logics/studies/results/al-farabi-logic-farabi-barbara-iff.json)

## Scope

The modal passage survives through Ibn Rushd. This test checks a direct inference between classes. It leaves open other proofs, the meaning of possibility and whether al-Fārābī adopted this reading generally.

## Sources and credit

- [SEP · al-Farabi’s Philosophy of Logic and Language](https://plato.stanford.edu/entries/al-farabi-logic/#CateLogi), §6.1, Categorical Logic, especially Syllogism 30.3 and Categories 124.14. Wilfrid Hodges and Therese-Anne Druart connect the third-figure argument later called Darapti to the requirement that the subject of a universal affirmative has a member.
- [SEP · al-Farabi’s Philosophy of Logic and Language](https://plato.stanford.edu/entries/al-farabi-logic/#ModaLogi), §6.3, Modal Logic, discussion of Ibn Rushd, Maqālāt 129.11–17. The authors explain why a premise about actual Bs may miss the individuals identified as possible Bs by the other premise.
- [Avicenna (Ibn Sina) on logic](https://iep.utm.edu/ibn-sina-avicenna-logic/), §6, The Categorical Syllogistic, discussion of Baroco and Kitāb al-Maqūlāt 124.14–15. Chatti quotes the claim about an empty subject and notes a difficulty in applying it consistently.
- [Remarks on al-Fārābī’s Missing Modal Logic and Its Effect on Ibn Sīnā](https://philpapers.org/archive/HODROA-3.pdf), §2.1, pp. 42–43, and appendix, passages B–D, pp. 66–67. Hodges translates Ibn Rushd’s report. He distinguishes loss of an immediately evident inference from a claim that no proof is possible.

## Compare

[Avicenna on reversing a negative premise](ibn-sina-logic.md) · [Aristotelian syllogisms and Stoic alternatives](logic-ancient.md)
