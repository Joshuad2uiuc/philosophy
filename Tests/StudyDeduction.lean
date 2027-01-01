module

import Philosophy.Logic.Studies.Deduction

namespace Tests.StudyDeduction

open Philosophy.Logic.Persistence Philosophy.Logic.Studies.Deduction
open Form

-- Closing the two temporary wiring assumptions leaves the disjunction open.
example (p q r : Form) : valid [disj p q] (imp (imp q r) (imp (imp p r) r)) := by
  have d := alarm.1 p q r
  have e : Proves [imp p r, imp q r, disj p q] r := by
    apply weaken d
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    exact ha.elim (fun h => .inr (.inr h)) (fun h => h.imp_right Or.inl)
  exact sound (discharge.mp (discharge.mp e))

example : ¬Proves [disj (atom 0) (atom 1), imp (atom 0) (atom 2)] (atom 2) :=
  alarm.2

-- A live alarm scenario satisfies all three premises.
example : assumes (sample [0, 7, 7])
    [disj (atom 0) (atom 1), imp (atom 0) (atom 2), imp (atom 1) (atom 2)] Site.root :=
  verified _ _ rfl

-- A discharged assumption cannot in general be dropped unconditionally.
example : Proves [] (imp (atom 0) (atom 0)) ∧ ¬Proves [] (atom 0) :=
  ⟨discharge.mp (.hyp (.head _)), fun d => counter [0] rfl (sound d)⟩

-- A compound claim works too. The decision is a premise for this claim alone.
example : valid [decision (conj (atom 0) (atom 1))]
    (imp (deny (deny (conj (atom 0) (atom 1)))) (conj (atom 0) (atom 1))) :=
  sound (stability_with_decision.1 _)

example : ¬Proves [] (decision (deny (atom 0))) :=
  double_negated_decision.2.2

-- At a terminal site all accessible stages coincide.
example (p q : Form) :
    holds (sample [2, 4]) (disj (imp p q) (imp q p)) Site.west := by
  refine linear_futures.1 _ _ ?_ p q
  rintro u v (bad | rfl) (bad' | rfl)
  · cases bad
  · cases bad
  · cases bad'
  · exact Or.inl (Or.inr rfl)

end Tests.StudyDeduction
