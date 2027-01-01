module

import Philosophy.Logic.Studies.Teams

namespace Philosophy.Tests.StudyTeams
open Philosophy.Logic.Studies.Teams

-- Filtering to two possible values permits a split even when a third is excluded.
example : Split (fun n : Nat => n = 4 ∨ n = 9) Constant Constant :=
  (two_constancies_iff _).mpr ⟨4,9,fun _ => id⟩

-- On complementary bit pairs, the first bit determines the second.
example : Wins (fun p => p.2 = !p.1) Prod.fst oddPair := by
  rw [← supply_iff_wins, parity_dependency]
  exact fun r s a b e => a.trans ((congrArg Bool.not e).trans b.symm)

example : ¬Wins (fun _ => True) Prod.fst oddPair := by
  rw [← supply_iff_wins, parity_dependency]
  exact fun h => Bool.false_ne_true (h (true,false) (true,true) trivial trivial rfl)

-- An answer which must reproduce the input cannot be constant across both inputs.
example : ¬Supply (fun _ => True) (@Eq Bool) (fun _ => ()) :=
  fun h => hidden_bit.2.1 ((supply_iff_wins ..).mp h)

-- No separated pair of strategies can make the outputs differ only on two false inputs.
example : ¬Branches Prod.fst Prod.snd (parity (fun a b => !(a || b))) :=
  fun h => Bool.false_ne_true ((rectangle_iff _).mp h).symm

end Philosophy.Tests.StudyTeams
