# Bulgakov on the I, the predicate and the copula

[Compare the nine readings and their individual proofs](Comparisons.md#bulgakovs-tragedy-of-philosophy).

[Lean modules](../Philosophy/Critiques/Bulgakov/) · [Readings](../Catalog/critiques/bulgakov/readings/) · [Results](../Catalog/critiques/bulgakov/results/) · [Tests](../Tests/Bulgakov.lean)

Two speakers disagree about what is here. One sees a tree, the other a house. Each uses the word *I*. Does the fact that both can use it mean that the word cannot pick out a particular person? The answer changes when we distinguish a report of the words from the situation in which someone speaks.

Sergij Bulgakov's *The Tragedy of Philosophy* asks a more ambitious question. Can a philosophical system start with one aspect of reality and derive everything else? He reads judgment as a clue to the structure of reality. In *I am …* the **subject** is the personal center of experience, the **predicate** expresses the nature disclosed in it and the **copula** (*am*) expresses their actual union. He argues that these three belong together and remain distinct. In his classification Fichte starts with the subject, Hegel with the predicate and Spinoza with the copula. These descriptions are Bulgakov's interpretations. [Russian text, I.1–2, pp. 325–326, 329][judgment]

## What would show that a starting point falls short?

In [Judgment.lean](../Philosophy/Critiques/Bulgakov/Judgment.lean), `Recovers view target` asks whether **one rule** turns the information in `view` into the right answer in every admitted case. Find two cases with the same information and different answers and the proposal fails (`no_recovery`). Conversely, if all cases with the same information agree on the answer, a rule exists given a fallback value for unused inputs (`recovery_iff`). This converse uses classical choice. It supplies no practical procedure for discovering the rule.

Our first check separates **occurring together** from **determining one another**. Imagine three lamps whose sockets are either all occupied or all empty. In one installation the first and third lamps always agree and the second displays the reverse. Inspect any socket and you know the entire display. In another installation, when all sockets are occupied, each lamp can vary independently. Both satisfy the same condition on presence. See `mutual_with_recovery` and `mutual_without_recovery`.

This comparison captures only one aspect of Bulgakov's account of mutual dependence. To challenge a particular derivation we still need a reason to admit cases that differ. The three studies below vary what counts as available information and ask whether the philosophers themselves grant the stronger starting point.

## Fichte and the blade of grass

**The objection.** Bulgakov asks what becomes of a particular insect or blade of grass if the world is derived from the I. A formal opposite, a check on activity and a determinate natural object are three different achievements. [I.2.A, pp. 350–353][fichte-main] · [Excursus III, pp. 510–514][fichte-critique]

**The reply.** Fichte says explicitly that the act of opposing cannot be obtained simply from the act of positing. Once opposition is given, the I fixes what is opposed to it as the non-I. For empirical life he also requires an *Anstoß*, a check that occasions activity. He denies that this introduces ready-made content from outside. Bulgakov himself records this qualification. [Fichte, *Grundlage*, §2 item 4 and opening of §3][fichte-first] · [Part III, §5][fichte-third] · [Bulgakov, pp. 503–506][fichte-check]

**The revision.** [Fichte.lean](../Philosophy/Critiques/Bulgakov/Fichte.lean) treats the initial cases as stages of an argument. `self_alone` leaves open whether opposition has been introduced. In `opposition_rule` the two sides of a contrast have labels. Specifying the I's side and giving the further act selects the opposite side. Dropping either input leaves the answer open.

Now grant both opposition and resistance in every encounter. In `check_and_content` these can be the same for grass and an insect. Add an observation of movement and restrict the sample so that every insect moves and grass stays still. The kind can now be recovered. Admit a still insect and the same observation fails. The movement test is ours. It also overlooks a resource in Fichte. The fact of resistance leaves open *how resistance feels*.

In [Part III, §7 and §10 item 21][fichte-third], Fichte distinguishes the experience of being checked from the object we infer. Touch can disclose hardness or softness, roughness or smoothness. In [Bulgakov’s example](https://predanie.ru/book/110096-tragediya-filosofii/?chapter=chapter_24), the question is what determines an insect or a blade of grass. Combine the two in `felt_resistance`. Keep the same I, opposition and stillness in every case. Suppose grass feels soft and smooth, and an insect may be hard and smooth or soft and rough. Softness alone can belong to either kind. So can smoothness. The pair suffices if every insect feels hard or rough. Admit a soft, smooth insect and the inference fails. That correlation is our sample restriction. Fichte supplies the distinctions of feeling, without claiming this rule for classifying organisms.

## Hegel and the two speakers

**The objection.** Bulgakov worries that a universal form of thought leaves no way to reach a particular I. He challenges Hegel's identification of the freely realized Concept with self-consciousness. [I.2.B, pp. 359–362][hegel-main] · [Excursus III, pp. 517–518][hegel-end]

**The reply.** In the [*Phenomenology*, §§101–103][phenomenology], both speakers appeal to the immediacy of seeing. That appeal gives neither priority. In the [*Science of Logic*, §§1290–1295][logic], Hegel introduces the comparison with the I as a clarification. He expressly includes individuality as well as universality. Reducing his Concept to a list of shared traits would lose this part of the reply.

**The revision.** In [Hegel.lean](../Philosophy/Critiques/Bulgakov/Hegel.lean), `rival_reports` gives each report an evidence type. The two speakers make different claims and each appeals to sight. If the verdict depends only on the kind of evidence offered, their standing must be equal. An earlier test required equal treatment of the people in the premise. This revision makes the limitation on evidence do the work. In `changed_evidence` the second speaker relies on hearsay instead. A rule admitting only firsthand reports can now distinguish them. Neither case decides which report is true.

Turn to reference. Keep the words and the order of turns fixed, then exchange the people. Every utterance changes speaker. A rule selecting someone using only that report cannot follow the exchange (`shared_predicates`). Once we know who opened and whether this is the reply, one rule works for both speakers (`situated_speech`).

Does the listener need a separate record of the turn? **That depends on the permitted conversations.** If either speaker can make the tree claim on either turn, knowing who opened and hearing the tree claim still leaves two possibilities. Restrict the conversation to the order of Hegel's example in `fixed_order`. The tree claim now identifies the opener and the house claim identifies the other person. The words reveal the turn. We still need the assignment of speakers.

`individuation` proves that a description identifies the speaker exactly when it distinguishes the two people. Both are speakers, but only one occupies the reserved seat in `richer_profile`. This answers the objection to a common rule for identification. It already assumes two people. Explaining how a self-conscious subject comes to be remains a separate problem.

## Spinoza and the bearer of love

**The objection.** Bulgakov reads Spinoza as denying divine personality while attributing intellectual self-love to God. He knows that Spinoza qualifies the human expression of that love. His challenge is that loving requires a personal center. [I.2.C, pp. 375–376][spinoza-main]

**The reply.** In the [*Ethics*][ethics], Ip31 distinguishes particular activities from the attribute of thought affirmed in IIp1. Vp17 and its corollary exclude passions and love involving a change in perfection. Vp32's corollary and Vp35–36 concern intellectual love. Human intellectual love is part of God's infinite self-love insofar as the divine activity is expressed through a particular mind. Treating both uses of *love* as a single passion would manufacture a conflict before reaching Bulgakov's objection.

**The revision.** [Spinoza.lean](../Philosophy/Critiques/Bulgakov/Spinoza.lean) assigns each activity one bearer at its own level of description. The finite mind and God occupy different roles within this model of attribution. The model imposes no second substance. It grants the critic that the finite mind is personal.

- `bare_being` shows that knowing there is a bearer, even of intellectual love, leaves open whether we are describing the entire activity or its human expression.
- In `participation` a human passion, a human expression of intellectual love and the whole divine activity coexist. Knowing whether the activity is a passion or a proper expression identifies its bearer in these three cases. Every intellectual love has a personal expression. The encompassing activity still has an impersonal bearer.
- `transfer` adds a principle that carries personality from the bearer of a constituent activity to the bearer of the whole. This suffices to reach Bulgakov's stronger requirement that each intellectual love have a personal bearer at its own level. The preceding model shows why the principle needs a defense.
- `personality_equivalences` reveals a sharper difficulty. Given the selected claims, the transfer rule, the personal requirement at every level and divine personality are equivalent. Applying transfer to the human expression gives divine personality directly. Conversely, if God is personal and we have already granted a personal human mind, all possible bearers here are personal. The personal requirement then implies transfer. So the proposed rule already commits us to the contested conclusion in this two-role model. A third bearer would reopen the converse.
- `personal_bridge` makes the conflict precise. Grant divine intellectual love, deny divine personality and require a personal bearer at each level. These commitments contradict one another. Keep the attributions and allow divine personality, or require only a personal expression, and a model exists. `claims_reading` checks both settings of divine personality.
- `finite_love_only` keeps the personal requirement and the denial of divine personality while retaining a real instance of human intellectual love. It gives up the attribution of intellectual love to God. That move sacrifices Vp35, so it cannot serve as Spinoza's own reply.

**One act, two attributions.** The proof of Vp36 goes beyond relating a part to a whole. The same activity is the human mind’s and God’s insofar as expressed through that mind. The first model recorded only the part relation. In `qualification_compatible` the part relation can be held fixed while the qualified attribution is supplied or left out. In `qualified_attribution` we supply it. The same act belongs directly to the human mind and to God through that mind. The mind is personal while God remains impersonal. Treating this qualified attribution as unqualified personal ownership would require another premise.

## Editions and limits

The page links above point to the printed pagination of S. N. Bulgakov, *Сочинения*, vol. I (Moscow, Nauka, 1993). The PDF page count changes relative to the printed numbers. In Stephen Churchyard's [English translation][english] (Angelico Press, 2020), see I.2.A, pp. 47–49, I.2.B, pp. 58–61 and I.2.C, pp. 74–75. The Hegel paragraph numbers for the *Logic* follow the linked online edition. References such as Vp35 mean part V, proposition 35.

The proofs test selected dependencies in explicit cases. A successful rule may presuppose the very beings a philosopher aims to explain. A failed rule may omit information the philosopher admits. The arguments for a Trinitarian ontology and the historical adequacy of the three classifications remain open. Codex assisted with source comparison, formalization, documentation and catalog records. Independent human review remains open.

[judgment]: https://predanie.clients-cdnnow.ru/uploads/ftp/bulgakov-sergey-niko/sochineniya-v-dvuh-tomah/bulgakov-s-n-sochinenia-v-dvukh-tomakh-tom-1-filosofia-khozyaystva-tragedia-filosofii-1993.pdf#page=324
[fichte-main]: https://predanie.clients-cdnnow.ru/uploads/ftp/bulgakov-sergey-niko/sochineniya-v-dvuh-tomah/bulgakov-s-n-sochinenia-v-dvukh-tomakh-tom-1-filosofia-khozyaystva-tragedia-filosofii-1993.pdf#page=349
[fichte-critique]: https://predanie.clients-cdnnow.ru/uploads/ftp/bulgakov-sergey-niko/sochineniya-v-dvuh-tomah/bulgakov-s-n-sochinenia-v-dvukh-tomakh-tom-1-filosofia-khozyaystva-tragedia-filosofii-1993.pdf#page=507
[fichte-check]: https://predanie.clients-cdnnow.ru/uploads/ftp/bulgakov-sergey-niko/sochineniya-v-dvuh-tomah/bulgakov-s-n-sochinenia-v-dvukh-tomakh-tom-1-filosofia-khozyaystva-tragedia-filosofii-1993.pdf#page=500
[fichte-first]: https://johann-gottlieb-fichte.org/works/grundlage-der-gesammten-wissenschaftslehre/erster-theil
[fichte-third]: https://johann-gottlieb-fichte.org/works/grundlage-der-gesammten-wissenschaftslehre/dritter-theil
[hegel-main]: https://predanie.clients-cdnnow.ru/uploads/ftp/bulgakov-sergey-niko/sochineniya-v-dvuh-tomah/bulgakov-s-n-sochinenia-v-dvukh-tomakh-tom-1-filosofia-khozyaystva-tragedia-filosofii-1993.pdf#page=358
[hegel-end]: https://predanie.clients-cdnnow.ru/uploads/ftp/bulgakov-sergey-niko/sochineniya-v-dvuh-tomah/bulgakov-s-n-sochinenia-v-dvukh-tomakh-tom-1-filosofia-khozyaystva-tragedia-filosofii-1993.pdf#page=514
[phenomenology]: https://www.marxists.org/reference/archive/hegel/works/ph/phaa.htm
[logic]: https://www.marxists.org/reference/archive/hegel/works/hl/hlnotion.htm
[spinoza-main]: https://predanie.clients-cdnnow.ru/uploads/ftp/bulgakov-sergey-niko/sochineniya-v-dvuh-tomah/bulgakov-s-n-sochinenia-v-dvukh-tomakh-tom-1-filosofia-khozyaystva-tragedia-filosofii-1993.pdf#page=374
[ethics]: https://www.gutenberg.org/files/3800/3800-h/3800-h.htm
[english]: https://angelicopress.com/products/the-tragedy-of-philosophy
