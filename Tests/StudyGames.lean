module

import Philosophy.Logic.Studies.Games

namespace Philosophy.Tests.StudyGames

open Philosophy.Logic.Studies.Games

-- The courier can avoid a loss. The guard can still select a decisive outcome.
example : ¬ Forces .courier (· = none) veto := by
  simp [veto, Forces]

-- The route order that guarantees passage also excludes a guard guarantee.
example : ¬ Forces .guard (fun x => ¬ x = true) (roads .guard) := by
  rcases determined (· = true) (roads .guard) with h | h
  · exact h.2
  · exact (h.2 roads_order.1).elim

-- The joint success is physically possible even in the overlapping case.
example : (∃ a, pumps a = (true, true)) ∧
    ¬ Can pumps (fun i => northCrew i ∨ southCrew .selector i)
      (fun x => x.1 = true ∧ x.2 = true) :=
  ⟨⟨fun _ => true, rfl⟩, shared_selector.2.2⟩

example : Can pumps (fun i => northCrew i ∨ southCrew .backup i)
    (fun x => x.1 = true ∧ x.2 = true) :=
  independent_crews

end Philosophy.Tests.StudyGames
