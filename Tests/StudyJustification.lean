module

import Philosophy.Logic.Studies.Justification

open Philosophy.Logic.Studies.Justification
open Divisibility

-- Same terms with a false input. The final divisibility claim happens
-- to be true but global factivity is lost.
example :
    let m := model (fun k => k ∣ 9) inputs
    holds m (.reason certificate three) ∧ holds m three ∧ ¬Factive m := by
  intro m
  refine ⟨divides_twenty_four.1, (by decide : 3 ∣ 9), ?_⟩
  intro ok
  exact (by decide : ¬12 ∣ 9) (ok check twelve rfl)
