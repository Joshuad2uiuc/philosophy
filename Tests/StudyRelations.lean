module

import Philosophy.Logic.Studies.Relations

namespace Tests.StudyRelations

open Philosophy.Logic.Studies.Relations
open Site

example : converse (comp bus (union train ferry)) port south := by
  rw [converse_comp]
  exact return_route.1

example : ¬ (∀ S T, comp bus (inter S T) = inter (comp bus S) (comp bus T)) := by
  intro h
  exact separate_hubs.2 (by rw [h]; exact separate_hubs.1)

/-- Restrict the first leg to one destination and common witnesses suffice. -/
example (S T : Rel Site) :
    comp train (inter S T) = inter (comp train S) (comp train T) :=
  (comp_inter_iff train).2 (fun _ _ _ h k => h.2.trans k.2.symm) S T

example : Included (comp bus ferry) approved :=
  (service_limit ferry (fun _ _ h => .inr h)).2 (fun _ _ h => h)

example : ¬ Included (comp bus (union train ferry)) approved := by
  intro safe
  have h := (service_limit _ (fun _ _ h => h)).1 safe red port (.inl ⟨rfl, rfl⟩)
  cases h.1

/-- The unrestricted residual also contains departures from unreachable hubs. -/
example : residual bus approved port north ∧ ¬ ferry port north := by
  constructor
  · rintro ⟨x, arrival, _⟩
    simp [converse, bus] at arrival
  · simp [ferry]

end Tests.StudyRelations
