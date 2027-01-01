module

import Philosophy.Logic.Studies.Quantum

namespace Tests.StudyQuantum

open Philosophy.Logic.Studies.Quantum

example :
    meet vertical (join horizontal vertical) =
      join (meet vertical horizontal) (meet vertical vertical) :=
  distribute .straight _ _ _ rfl rfl rfl

example : ¬Compatible horizontal rising := by
  rw [← split_iff]
  decide

example : condition falling vertical ≠ meet falling vertical := by
  rw [Ne, condition_eq_meet_iff]
  decide

example : condition falling rising = .zero :=
  condition_ray .diagonal .diagonal true false

example : LocalTruth (pick true false) ∧
    pick true false (meet vertical rising) ≠
      (pick true false vertical && pick true false rising) :=
  ⟨local_truth _ _, by decide⟩

end Tests.StudyQuantum
