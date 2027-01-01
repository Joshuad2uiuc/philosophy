module

import Philosophy.Logic.Studies.Lambda

namespace StudyLambda
open Philosophy.Logic.Studies.Lambda Term

/- Both strategies look under an abstraction. -/
example (order : Order) :
    nextStep order (lam (app (lam (var 1)) (var 2))) = some (lam (var 0)) := by
  cases order <;> rfl

/- A free variable crossing two more binders shifts twice. -/
example :
    beta (lam (lam (app (var 2) (var 1)))) (var 3) =
      lam (lam (app (var 5) (var 1))) := rfl

/- A redex in an unused argument need not survive. -/
example (arg : Term) (i : Nat) : ¬Free i (beta (lam (var 0)) arg) := by
  rw [free_beta]
  simp [Free]

/- A self-loop is still an available step at every finite depth. -/
example (n : Nat) : ¬∃ t, run .rightmost n discardLoop = some t ∧ Normal t := by
  rintro ⟨t, runTo, stop⟩
  rw [strategy_boundary.2.2.1 n] at runTo
  cases runTo
  exact strategy_boundary.2.2.2 stop

end StudyLambda
