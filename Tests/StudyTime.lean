module

import Philosophy.Logic.Studies.Time

/-! Clients can use linear obligations and test visible runs against both controllers. -/
namespace Tests.StudyTime
open Philosophy.Logic.Studies.Time

example : strongUntil (fun t => t < 5) (fun t => t = 5) 0 := by
  apply handoff (request := fun t => t = 3)
  · exact ⟨3, by decide, rfl, fun _ _ h => Nat.lt_trans h (by decide)⟩
  · exact fun _ _ h => ⟨5, by omega, rfl, fun _ _ lt => lt⟩

open Tree in
example :
    let redUntilTwo := fun run : Nat → Bool =>
      strongUntil (fun i => run i = false) (fun i => i = 2) 0
    everyTrace (signal false) .start redUntilTwo ∧
    everyTrace (signal true) .start redUntilTwo := by
  intro p
  have early : everyTrace (signal true) .start p := by
    intro input
    refine ⟨2, by decide, rfl, ?_⟩
    intro i _ lt
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  exact ⟨(same_traces p).mp early, early⟩

end Tests.StudyTime
