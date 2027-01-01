[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Attack.lean) · [Client tests](../../Tests/StudyAttack.lean) · [Assumptions](../../Catalog/logics/studies/readings/dung.json)

# Dung’s abstract argumentation

**Which arguments can we accept together when they challenge one another?**

A set defends an argument by attacking every attacker. A set is admissible if it is conflict-free and defends all its members. Preferred extensions are maximal under inclusion among the admissible sets. A stable extension is a conflict-free set that attacks every outsider. The grounded extension is the smallest set containing exactly the arguments it defends.

## Can a lighting log restore the inference that a red-looking sample is red?

A claim about tinted light initially defeats the inference. Once the log is taken to apply to this viewing, it challenges the tint claim. The log is unopposed, so the grounded extension now includes the original inference.

[`Lamp.reinstatement`](../../Philosophy/Logic/Studies/Attack.lean#L130) · [Record](../../Catalog/logics/studies/results/dung-lamp-reinstatement.json)

## Can every preferred extension support a road closure while the reason remains disputed?

Yes. Rival accounts blame a landslide or a flood. They attack each other and both challenge an all-clear notice that opposes a detour. Each preferred extension accepts one account and the detour. Neither account is common to both. Every argument faces an attack, so the grounded extension is empty.

[`Road.rival_accounts`](../../Philosophy/Logic/Studies/Attack.lean#L236) · [Record](../../Catalog/logics/studies/results/dung-road-rival-accounts.json)

## Must a preferred extension attack every argument it leaves out?

No. With A attacking B, B attacking C and C attacking A, defending any member of the cycle requires accepting its target too. Only an independent fourth argument survives in the preferred extension. No stable extension exists. Removing the attack from C to A makes A, C and the independent argument a stable set.

[`Cycle.break_cycle`](../../Philosophy/Logic/Studies/Attack.lean#L303) · [Record](../../Catalog/logics/studies/results/dung-cycle-break-cycle.json)

## Scope

We supply the attacks and say which arguments support each claim. The graph alone cannot tell us which objections are sound. Acceptance in some preferred extension is credulous. Acceptance in every preferred extension is skeptical and can go beyond grounded acceptance.

## Sources and credit

- [SEP · Non-monotonic Logic](https://plato.stanford.edu/entries/logic-nonmonotonic/#ArgSec), §3.3, Argument-based approaches. Christian Strasser and G. Aldo Antonelli present Dung’s attack graphs and two skeptical tests attributed to Henry Prakken. The lamp adapts their discussion of John Pollock’s red-light objection. The road example uses their four-argument diagram.
- [On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games](https://doi.org/10.1016/0004-3702%2894%2900041-X), §§2.1–2.2, Definitions 5–7, 13, 16 and 20, Lemma 15 and Remark 26. Dung defines defense, admissibility and three extension semantics. He explains why every stable extension is preferred and why agreement across preferred extensions can exceed grounded acceptance.

## Compare

[Reiter’s default logic](reiter.md) · [Moore’s autoepistemic logic](autoepistemic.md)
