module

import Philosophy.Logic.Studies.Combinators

namespace StudyCombinatorsTests
open Philosophy.Logic.Studies.Combinators
open Term

/- The larger identity is already normal, although its result on a free
variable is exactly the same as the smaller one's. -/
example : Reduces (app (app (app S K) (app K K)) (var 3)) (var 3) ∧
    ¬ Reduces (identity : Term Nat) (app (app S K) (app K K)) :=
  ⟨(identity_observations.1 (var 3)).2, identity_observations.2.2.2.1⟩

/- Compile the body of λx. y (x x) with y free. Both copies of the
argument survive, and the original head is still the free variable. -/
example : Reduces
    (app (bracket (app (var (some 1)) (app (var none) (var none)))) (var 0))
    (app (var 1) (app (var 0) (var 0))) :=
  bracket_applied (app (var (some 1)) (app (var none) (var none))) (var 0)

/- With K as the function, one more argument exposes the fixed point again. -/
example : Reduces (app (fixed K) (var 0)) (fixed K) :=
  ((fixed_unfolds K).left _).trans (Step.discard _ _).reduces

/- The cycle needs no variables. -/
example :
    let t : Term Empty := app (app K K) (app duplicate duplicate)
    Step t K ∧ ∃ u, Step t u ∧ u ≠ t ∧ Reduces u t :=
  ⟨(reduction_choice K normal_k).1.1, (reduction_choice K normal_k).2⟩

end StudyCombinatorsTests
