module

import Philosophy.Critiques.Ontological.Kant

namespace Tests.KantCritique

open Philosophy.Critiques.Ontological.Kant
open Philosophy.Arguments.DivineExistence
open Philosophy.Arguments.Ontological.ScottKB

-- The unchanged maximal content resists imagined absence while having
-- no actual realization. The other ordering still compares the two.
example :
    let m := Cancellation.withdraw (Anselm.exampleReading false false) true
    m.greater true false ∧ ¬Anselm.CanDeny m true ∧ ¬Anselm.Realized m true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, deny, _, missing⟩ := Cancellation.anselm
  exact ⟨⟨rfl, rfl⟩, deny, missing⟩

-- Dropping a required perfection changes the original result on the wise
-- individual who appears only at the alternative world.
example :
    let m := Determination.wise
    (Fifth.realization m ↔ Fifth.actualInstance m) ∧
    Determination.qualitative m true true ∧ ¬Fifth.exemplifies m true true := by
  obtain ⟨meaning, all, perfect, clear, _, stable⟩ := Determination.wise_premises
  obtain ⟨_, _, qualitative, missing, _⟩ := Determination.descartes
  exact ⟨Cancellation.realization_iff _ meaning all perfect clear stable, qualitative, missing⟩

example : ¬Fifth.realization Fifth.divided ∧ Fifth.actualInstance Fifth.inhabited := by
  obtain ⟨_, _, _, _, _, _, _, _, no, _, _, yes⟩ := Cancellation.descartes
  exact ⟨no, yes⟩

-- The content-only restriction has a counterexample when the ordering
-- of presentations is allowed to depend on something else.
example :
    let m := Anselm.exampleReading false false
    Determination.faithful m Determination.face ∧
    Anselm.RealityRank m ∧ ¬Anselm.RealityRank Determination.tiedReading := by
  obtain ⟨same, _, _, _, _, _, no, _, yes, _⟩ := Determination.anselm
  exact ⟨same, yes, no⟩

-- A finite test of any size, even one explicitly including existence,
-- cannot force a common witness for the infinite family.
example (qs : List Nat) :
    let m := Cancellation.levels false
    Leibniz.compatible m (fun q => q ∈ (m.existence :: qs)) ∧
    ¬Leibniz.compatible m (Leibniz.perfection m) := by
  obtain ⟨finite, _, _, _, _, no, _⟩ := Cancellation.leibniz
  exact ⟨finite _, no⟩

example :
    let m := Leibniz.exampleFrame false
    ¬(∀ w x, m.present w x → m.present m.here x) ∧
    Leibniz.compatible m (Leibniz.perfection m) := by
  obtain ⟨_, cost, _, _, possible, miss, _⟩ := Determination.leibniz
  exact ⟨fun h => miss ((cost false).mpr h), possible⟩

-- A positive property need not have a bearer in common with all the rest.
open Philosophy.Arguments.Ontological.ScottKB.Tests in
example :
    (∀ q, majority q () → ex q ()) ∧ ¬ex (G majority) () := by
  obtain ⟨_, _, _, _, _, _, each, _, _, absent, _⟩ := Cancellation.scott
  refine ⟨?_, absent⟩
  intro q h
  obtain ⟨_, rfl, witness⟩ := each q () h
  exact witness

-- Even a two-world symmetric model satisfying all Scott axioms defeats
-- a rule requiring each positive feature to make a modal division.
example :
    let p := pointed (fun b : Bool => b)
    Scott Eq p ∧ ¬(∀ f, p f false → Determination.divides Eq
      (fun _ _ => True) (fun _ _ => True) f false) := by
  obtain ⟨sc, sym, _⟩ := two_world_model
  exact ⟨sc, fun h => Determination.no_modal_division sym _ _ _ (h _ (sc.a5 false))⟩

end Tests.KantCritique
