module

import Philosophy.Logic.Studies.Repairs

namespace StudyRepairs
open Philosophy.Logic.Bilateral
open Philosophy.Logic.Studies
open Philosophy.Logic.Studies.Repairs
open Philosophy.Examples.Paradox.Parcel

example : MinimalLP.Consequence reports south ∧
    ¬MinimalLP.Consequence Scans.update south :=
  ⟨Scans.before.2.2.2.1, Scans.after.2.2.2⟩

example : ¬(∀ p, Certified Scans.update p ↔ MinimalLP.Consequence Scans.update p) :=
  fun h => Scans.after.2.2.2 ((h south).mp (Scans.after.2.2.1 south).1)

example : MinimalLP.Minimal Scans.update conflicting ∧
    ¬Consistency.satisfies conflicting (Consistency.checked Scans.update Scans.update) :=
  ⟨Scans.surviving, fun h => Scans.after.1 ⟨conflicting,h⟩⟩

/-- A one-atom language illustrates the second branch of agreement.
Both signs are required for the only atom. A minimal model still exists. -/
abbrev rain : Formula Unit := .atom ()
abbrev wet := pair rain rain.neg

theorem forced {v} (m : Models LP wet v) (a : Unit) : v a = .glut := by
  cases a
  exact MinimalLP.glut (m.holds rain (.inl rfl)) (m.holds rain.neg (.inr rfl))

example : (∃ v, MinimalLP.Minimal wet v) ∧ ¬Satisfiable Bivalent wet ∧
    (∀ p, Certified wet p ↔ MinimalLP.Consequence wet p) := by
  obtain ⟨v,h⟩ := lp_satisfiable wet
  refine ⟨⟨v, h, ?_⟩, ?_, (agreement wet).mpr (.inr (fun _ m => forced m.model))⟩
  · rintro w m ⟨_, a, _, denied⟩
    exact denied (forced m a)
  · rintro ⟨w, m⟩
    exact ((bivalent_iff _).mp (m.admissible ())).2
      ⟨m.holds rain (.inl rfl), m.holds rain.neg (.inr rfl)⟩

end StudyRepairs
