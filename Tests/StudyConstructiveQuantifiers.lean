module

import Philosophy.Logic.Studies.ConstructiveQuantifiers

namespace Tests.StudyConstructiveQuantifiers

open Philosophy.Logic.Studies.ConstructiveQuantifiers

example : (witness Delayed.positive).neg.neg.atNode false ∧
    ¬(witness Delayed.positive).atNode false :=
  ⟨(negative_test _ _).mp Delayed.sample.2.1, Delayed.sample.2.2.1⟩

example : (every fun x => (Delayed.positive x).neg).neg.atNode true :=
  witness_excludes_denial Delayed.positive true true (Delayed.frame.refl _)
    Delayed.sample.2.2.2.1

example : ¬(witness fun x => (Fork.appointed x).neg.neg).atNode none :=
  Fork.split_decision.2.2.1

example (q : Claim Fork.frame) : Valid (shift q Fork.appointed) :=
  constant_shift Fork.split_decision.1 q _

example : ¬Constant Roster.frame :=
  fun h => Roster.newcomer.2.2.2.2.2.2 ((shift_iff _).mpr h Roster.closed Roster.checked)

example : Valid ((Roster.closed.disj (every Roster.checked)).imp
    (every fun x => Roster.closed.disj (Roster.checked x))) :=
  distribute _ _

example : (every Roster.checkedAgain).atNode false ∧ ¬(every Roster.checked).atNode false :=
  ⟨Roster.no_newcomer.2.2.2.1, fun all => Roster.newcomer.2.2.2.2.2.1 (.inr all)⟩

end Tests.StudyConstructiveQuantifiers
