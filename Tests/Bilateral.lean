module

import Philosophy.Logic.Bilateral.Examples

namespace BilateralTests
open Philosophy.Logic.Bilateral
open Philosophy.Logic.Bilateral.Counterexample

/- A gap and a glut are both fixed by negation. They give different
answers to excluded middle. -/
example : Evidence.gap.neg = Evidence.gap ∧ Evidence.glut.neg = Evidence.glut :=
  ⟨rfl, rfl⟩

example : FDE Evidence.gap ∧ ¬LP Evidence.gap :=
  ⟨trivial, fun h => h.elim Bool.false_ne_true Bool.false_ne_true⟩

example : LP Evidence.glut ∧ ¬Bivalent Evidence.glut :=
  ⟨.inl rfl, fun h => ((bivalent_iff _).mp h).2 ⟨rfl, rfl⟩⟩

example : Holds assignment p ∧ Holds assignment p.neg ∧ ¬Holds assignment q :=
  ⟨rfl, rfl, explosion.fails⟩

example : Satisfiable LP (pair p p.neg) ∧ ¬Satisfiable Bivalent (pair p p.neg) :=
  ⟨explosion.satisfiable, classical_contradiction_unsatisfiable p⟩

/- Keep the premises fixed and vary the goal. -/
example : Entails FDE (pair p p.neg) (p.conj p.neg) ∧ ¬Entails FDE (pair p p.neg) q :=
  ⟨(of_premise (.inl rfl)).adjoin (of_premise (.inr rfl)), not_fde_explosion⟩

example : Valid LP ((p.conj (p.material q)).material q) ∧
    ¬Entails LP (pair p (p.material q)) q :=
  ⟨lp_detachment_formula p q, not_lp_material_detachment⟩

example : Valid LP ((p.conj p.neg).material q) ∧ ¬Entails LP (pair p p.neg) q :=
  ⟨lp_explosion_formula p q, not_lp_explosion⟩

example : Entails Bivalent (pair p (p.material q)) q ∧
    BooleanEntails (pair p (p.material q)) q :=
  ⟨classical_material_detachment p q, classical_iff_boolean.mp (classical_material_detachment p q)⟩

/- Local consistency suffices. Here q is true only, p is both, and both
premises really hold. No bivalent assignment is assumed. -/
def mixed (i : Bool) : Evidence := if i then .trueOnly else .glut

example : ¬Admissible Bivalent mixed ∧
    Models LP (pair q (q.material p)) mixed ∧ Holds mixed p := by
  have a : Admissible LP mixed := by
    intro i
    cases i <;> exact .inl rfl
  have consistent : (eval mixed q).Consistent := fun h => Bool.false_ne_true h.2
  have accepted : Holds mixed (q.material p) := rfl
  exact ⟨fun h => ((bivalent_iff _).mp (h false)).2 ⟨rfl, rfl⟩,
    models_pair_iff.mpr ⟨a, rfl, accepted⟩,
    detach_of_consistent consistent rfl accepted⟩

/- Excluding gaps only for a different atom does not suffice. -/
def partialInfo (i : Bool) : Evidence := if i then .gap else .trueOnly

example : Countermodel FDE (pair p (p.disj p.neg)) (q.disj q.neg) partialInfo :=
  ⟨models_pair_iff.mpr ⟨fun _ => trivial, rfl, rfl⟩, Bool.false_ne_true⟩

example : Entails FDE (withConclusionEM (pair p (p.disj p.neg)) (q.disj q.neg))
    (q.disj q.neg) :=
  (lp_iff_fde_with_conclusion_em ..).mp
    ((lp_excluded_middle q).weaken (fun _ h => h.elim))

/- The extra FDE premises can be local to the conclusion. They need not
turn every FDE model into an LP model. -/
example : Models FDE (withConclusionEM (fun _ => False) p) partialInfo ∧
    ¬Admissible LP partialInfo := by
  refine ⟨⟨fun _ => trivial, ?_⟩, fun h =>
    (h true).elim Bool.false_ne_true Bool.false_ne_true⟩
  rintro _ (h | ⟨i, hi, rfl⟩)
  · exact h.elim
  change i = false at hi
  subst i
  rfl

/- The classical rule of detachment has satisfiable premises, unlike
classical explosion. The two LP counterexamples use the same witness. -/
example : Satisfiable Bivalent (pair p (p.material q)) :=
  ⟨fun _ => .trueOnly, models_pair_iff.mpr ⟨fun _ => rfl, rfl, rfl⟩⟩

example : Countermodel LP (pair p p.neg) q assignment ∧
    Countermodel LP (pair p (p.material q)) q assignment :=
  ⟨explosion, material_countermodel_iff.mpr explosion⟩

end BilateralTests
