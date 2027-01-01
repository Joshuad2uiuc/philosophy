module

import Philosophy.Epistemology.Knowledge.Goldman

/-! An outside reader imports only the last paper. -/

namespace Tests.Knowledge
open Philosophy.Epistemology.Knowledge

-- Clark reuses the earlier evidence model. Goldman can now discharge
-- Gettier's negative judgment for any test requiring a connection here.
example (knows : Philosophy.Arguments.Gettier.Reconstruction.Ford.City → Prop)
    (h : knows .barcelona → Goldman.Connected (Goldman.Barcelona.paths True False False False)) :
    ¬ (∀ c, (Gettier.conclusion c).JTB → knows c) :=
  Gettier.insufficient knows (fun k => Goldman.Barcelona.original.2 (h k))

open Clark Clark.Testimony in
example : Immediate (claim guess) (chain guess) ∧ ¬Revised (claim guess) (chain guess) ∧
    Revised (claim accurate) (chain accurate) ∧ ¬Revised (claim sold) (chain sold) :=
  ⟨invention.1, invention.2.2.2, informed.2.2.2, sale.2.2.2.2.1⟩

open Goldman Goldman.Barcelona in
example : (belief (paths False False True True)).JTB ∧
    ¬ Connected (paths False False True True) ∧
    ¬ Connected (paths False True False True) ∧
    ¬ Connected (paths True True True False) ∧ Connected (paths False True True True) :=
  ⟨apparent_letter.1, apparent_letter.2.1, apparent_letter.2.2, use_matters⟩

open Goldman Goldman.Office
example : ¬ EveryGround (paths reliableJones both) ∧ SomeGround (paths reliableJones both) ∧
    Connected (paths reliableJones both) :=
  ⟨two_grounds.2, (some_iff _ _).mpr trivial, two_grounds.1⟩

example (u : Person → Prop) :
    SomeGround (paths reliableJones u) ↔ Connected (paths reliableJones u) :=
  (agreement _ _).mpr (fun _ => ⟨rfl, Or.inl rfl⟩)

-- Both reports have a source, but they concern different employees.
example :
    let s : Sources := ⟨owns, fun i => i = .brown⟩
    SomeGround (paths s both) ∧ ¬ Connected (paths s both) := by
  intro s
  exact ⟨(some_iff _ _).mpr trivial,
    fun h => Person.noConfusion ((connection_iff _ _).mp h).2.2⟩

example :
    let s : Sources := ⟨fun _ => False, employed⟩
    SomeGround (paths s owns) ∧ ¬Connected (paths s owns) :=
  ⟨every_some broken_source.1, broken_source.2⟩

end Tests.Knowledge
