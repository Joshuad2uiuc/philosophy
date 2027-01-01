[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Argumentation.lean) · [Client tests](../../Tests/StudyArgumentation.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-informal.json)

# Informal logic of appeals to expert opinion

**Which claims can a historian defend by appealing to an expert on the date of a letter?**

We turn the critical questions into requirements for accepting an appeal. The expert’s statement must be possible and entail the proposed claim, which must also fit the other relevant expert reports jointly.

## Can we credit the handwriting expert with dating the letter to 1888?

The expert allows both 1888 and 1892. A postmark leaves 1888 or 1912, so an appeal for a date before 1900 passes. Attributing 1888 alone to the handwriting expert overstates that report.

[`Letter.attribution`](../../Philosophy/Logic/Studies/Argumentation.lean#L115) · [Record](../../Catalog/logics/studies/results/logic-informal-letter-attribution.json)

## Does agreement with each of two other reports separately keep the appeal for an early date intact?

No. The postmark allows 1888 or 1912. The watermark allows 1892 or 1912. Each permits an early date, but together they leave only 1912.

[`Letter.combined`](../../Philosophy/Logic/Studies/Argumentation.lean#L126) · [Record](../../Catalog/logics/studies/results/logic-informal-letter-combined.json)

## Can a weaker summary hide a disagreement between the source and a peer?

Yes. Suppose the expert now specifies 1888. The watermark permits 1892 or 1912. The summary that the letter predates 1900 passes at 1892, while checking the actual assertion exposes the conflict.

[`Letter.weak_summary`](../../Philosophy/Logic/Studies/Argumentation.lean#L139) · [Record](../../Catalog/logics/studies/results/logic-informal-letter-weak-summary.json)

## Scope

Expertise, credibility, trust and evidential backing are supplied judgments. This test cannot establish the actual date, assess the sources independently or model the dialogue over who must answer an objection.

## Sources and credit

- [SEP · Informal Logic](https://plato.stanford.edu/entries/logic-informal/#Tes), §4.4, Argument(ation) Schemes, full version of the argument from authority. Leo Groarke distinguishes answering critical questions in context from making the answers requirements of the scheme. We adopt the latter approach and specify a joint consistency test.
- [Common Knowledge in Argumentation](https://philarchive.org/archive/MACCKA), §2.3, Argumentation Schemes and Fallacies, manuscript p. 14, CQ1–CQ6 on expert opinion. Walton and Macagno distinguish six questions and explain how a challenge can shift the burden of proof. The archive scenario is our own.

## Compare

[Dignāga’s wheel of reasons](logic-india.md) · [What valid arguments require of believers](logic-normative.md)
