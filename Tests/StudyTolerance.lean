module

import Philosophy.Logic.Studies.Tolerance

open Philosophy.Logic.Bilateral Philosophy.Logic.Studies.Tolerance

example : ST free (pair Switch.signal (Switch.signal.material Switch.pending)) Switch.pending :=
  baseST.mpr (classical_material_detachment _ _)

example : ¬ ST Switch.fixed Switch.empty Switch.signal :=
  Switch.masked_cut.2.2.1

example : TS Switch.reliable (fun p => p = Switch.signal) Switch.signal := by
  apply (identity_iff ..).mpr
  intro v a h
  have b : Bivalent (eval v Switch.signal) := a.2
  rw [h] at b
  exact Bool.false_ne_true b

example : ¬ TS free (pair Switch.signal Switch.signal) Switch.signal := baseTS _ _

open Philosophy.Logic.Studies.Tolerance.Switch

/-- The same conjunction can support its reliable component while
failing to support the entire conjunction. -/
example : TS reliable testimony signal ∧ ¬ TS reliable testimony report :=
  ⟨reliable_projection.1, projection_cut.2⟩

/-- A least valuation is enough to show that adding a middle constant
does not rescue this TS rule. -/
example : ¬ TS fixed testimony signal := by
  let u := fun _ : Bool => Evidence.gap
  have start : allowed fixed u := ⟨fun _ e => Bool.false_ne_true e.1, rfl⟩
  have least : ∀ w, allowed fixed w → ∀ i, (u i).Below (w i) := fun _ _ _ =>
    ⟨fun t => (Bool.false_ne_true t).elim, fun f => (Bool.false_ne_true f).elim⟩
  intro h
  rcases (leastTS start least).mp h with impossible | forced
  · exact impossible ⟨u, start, by rintro _ rfl; rfl⟩
  · exact Bool.false_ne_true (forced u start)
