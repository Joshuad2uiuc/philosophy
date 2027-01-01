module

public import Philosophy.Logic.Bilateral.Comparison

/-!
# Inferences that distinguish the three readings

Priest's LP counterexample to material detachment uses a premise that is
both true and false and a consequent that is false only (Priest 1979, §V, p. 227). The same assignment
also refutes explosion. The fixed-point results below describe what follows
if a sentence and its negation have the same semantic value. They make no
claim about how a language can refer to its own sentences.
-/

@[expose] public section
namespace Philosophy.Logic.Bilateral

universe u
variable {α : Type u}

/-- A local model of the constraint obtained by identifying the value of a
liar sentence with the value of its own negation. FDE admits two solutions. -/
theorem neg_fixed_iff (e : Evidence) :
    e = e.neg ↔ e = Evidence.gap ∨ e = Evidence.glut := by
  rcases e with ⟨p, n⟩
  cases p <;> cases n <;> decide

theorem lp_liar_iff (e : Evidence) (h : LP e) :
    e = e.neg ↔ e = Evidence.glut := by
  rw [neg_fixed_iff]
  refine ⟨fun k => k.resolve_left ?_, Or.inr⟩
  rintro rfl
  exact h.elim Bool.false_ne_true Bool.false_ne_true

theorem no_bivalent_liar (e : Evidence) (h : Bivalent e) : e ≠ e.neg := by
  obtain ⟨a, b⟩ := (bivalent_iff e).mp h
  intro k
  rw [(lp_liar_iff _ a).mp k] at b
  exact b ⟨rfl, rfl⟩

/-- For a constant assignment at a negation fixed point, even formulas with
arbitrarily nested connectives keep that same value. -/
theorem eval_fixed (e : Evidence) (h : e = e.neg) (p : Formula α) :
    eval (fun _ => e) p = e := by
  induction p with
  | atom => rfl
  | neg a ih => rw [eval, ih, ← h]
  | conj a b ha hb => simp [eval, ha, hb, Evidence.conj]
  | disj a b ha hb => simp [eval, ha, hb, Evidence.disj]

/-- Every premise set in this constant-free language has a joint LP model. -/
theorem lp_satisfiable (Γ : Premises α) : Satisfiable LP Γ := by
  refine ⟨fun _ => .glut, fun _ => .inl rfl, ?_⟩
  intro p _
  unfold Holds
  rw [eval_fixed .glut rfl]
  rfl

/-- In the same fragment the all-gap assignment refutes every formula in FDE. -/
theorem not_fde_valid (p : Formula α) : ¬Valid FDE p := by
  intro h
  have t := valid_iff.mp h (fun _ => .gap) (fun _ => trivial)
  unfold Holds at t
  rw [eval_fixed .gap rfl] at t
  exact Bool.false_ne_true t

theorem not_fde_excluded_middle (p : Formula α) : ¬Valid FDE (.disj p p.neg) :=
  not_fde_valid _

theorem classical_contradiction_unsatisfiable (p : Formula α) :
    ¬Satisfiable Bivalent (pair p p.neg) := by
  rintro ⟨v, m⟩
  obtain ⟨d, a, b⟩ := models_pair_iff.mp m
  exact ((bivalent_iff _).mp (eval_bivalent v p d)).2 ⟨a, b⟩

namespace Counterexample

/-- The Booleans here name two different atoms. Neither is a truth constant. -/
abbrev p : Formula Bool := .atom false
abbrev q : Formula Bool := .atom true

def assignment : Bool → Evidence
  | false => .glut
  | true => .falseOnly

theorem admissible : Admissible LP assignment := by
  intro a
  cases a
  · exact .inl rfl
  · exact .inr rfl

theorem explosion : Countermodel LP (pair p p.neg) q assignment :=
  ⟨models_pair_iff.mpr ⟨admissible, rfl, rfl⟩, Bool.false_ne_true⟩

theorem material_detachment : Countermodel LP (pair p (p.material q)) q assignment :=
  material_countermodel_iff.mpr explosion

/-- Even two designated material implications can relate unequal values.
They cannot generally replace the equality used in the fixed-point test. -/
theorem two_way_material :
    Holds assignment (p.material q) ∧ Holds assignment (q.material p) ∧
      eval assignment p ≠ eval assignment q :=
  ⟨rfl, rfl, fun h => Bool.false_ne_true (congrArg Evidence.positive h.symm)⟩

end Counterexample

open Counterexample

theorem not_lp_explosion : ¬Entails LP (pair p p.neg) q :=
  explosion.not_entails

theorem not_lp_material_detachment : ¬Entails LP (pair p (p.material q)) q :=
  material_detachment.not_entails

theorem not_fde_explosion : ¬Entails FDE (pair p p.neg) q :=
  fun h => not_lp_explosion (fde_to_lp h)

theorem not_fde_material_detachment : ¬Entails FDE (pair p (p.material q)) q :=
  fun h => not_lp_material_detachment (fde_to_lp h)

/-- The formula internalizing explosion is LP-valid even though explosion
fails as a rule of LP consequence. -/
theorem lp_explosion_formula (a b : Formula α) : Valid LP ((a.conj a.neg).material b) :=
  (lp_material_pair_iff_classical_entails ..).mpr (classical_explosion a b)

theorem lp_detachment_formula (a b : Formula α) :
    Valid LP ((a.conj (a.material b)).material b) :=
  (lp_material_pair_iff_classical_entails ..).mpr (classical_material_detachment a b)

end Philosophy.Logic.Bilateral
end
