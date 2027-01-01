module

public import Philosophy.Logic.Bilateral.Consequence

/-!
# What survives a change of admissible assignments?

The same information order proves two different results. An LP assignment has
a bivalent assignment below it. This suffices for preserving validity from
classical logic to LP. An FDE assignment has an LP assignment above it, so
preserving the value of a proposed conclusion suffices to lift a countermodel
from FDE to LP. In both arguments the formula language matters.

The validity comparison and the two-premise internalization formalize
propositional cases of Priest (1979), §V, Theorems 2 and 3. The restriction
of the extra FDE premises to atoms of the conclusion is a further comparison.
-/

@[expose] public section
namespace Philosophy.Logic.Bilateral

universe u

/-- Neither component can be lost as information increases. -/
def Evidence.Below (e f : Evidence) : Prop :=
  (e.positive = true → f.positive = true) ∧ (e.negative = true → f.negative = true)

variable {α : Type u} {v w : α → Evidence}

theorem eval_mono (h : ∀ a, (v a).Below (w a)) (p : Formula α) :
    (eval v p).Below (eval w p) := by
  induction p with
  | atom a => exact h a
  | neg a ih => exact ⟨ih.2, ih.1⟩
  | conj a b ha hb =>
    simp only [eval, Evidence.conj, Evidence.Below, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨And.imp ha.1 hb.1, Or.imp ha.2 hb.2⟩
  | disj a b ha hb =>
    simp only [eval, Evidence.disj, Evidence.Below, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨Or.imp ha.1 hb.1, And.imp ha.2 hb.2⟩

theorem bivalent_below (e : Evidence) (h : LP e) : (Evidence.ofBool e.positive).Below e := by
  refine ⟨id, fun k => h.resolve_left ?_⟩
  intro t
  change (!e.positive) = true at k
  simp [t] at k

/-- Priest's validity comparison for the constant-free propositional fragment.
Deleting a glut can lose a premise, so this proof does not extend to arbitrary
consequence with premises. -/
theorem lp_valid_iff_classical (p : Formula α) : Valid LP p ↔ Valid Bivalent p := by
  refine ⟨lp_to_classical, fun h => valid_iff.mpr ?_⟩
  intro v a
  have t : Holds (Evidence.ofBool ∘ (Evidence.positive ∘ v)) p :=
    valid_iff.mp h _ (fun _ => rfl)
  exact (eval_mono (fun i => bivalent_below _ (a i)) p).1 t

/-- Mark exactly the atoms mentioned by a formula. -/
def Formula.Occurs (a : α) : Formula α → Prop
  | .atom b => a = b
  | .neg p => Occurs a p
  | .conj p q | .disj p q => Occurs a p ∨ Occurs a q

theorem eval_congr (p : Formula α) (h : ∀ a, p.Occurs a → v a = w a) :
    eval v p = eval w p := by
  induction p with
  | atom a => exact h a rfl
  | neg a ih => rw [eval, eval, ih h]
  | conj a b ha hb | disj a b ha hb =>
    rw [eval, eval, ha (fun i t => h i (.inl t)), hb (fun i t => h i (.inr t))]

/-- Add both components exactly where neither is present. -/
def Evidence.fill (e : Evidence) : Evidence :=
  if e = Evidence.gap then Evidence.glut else e

theorem fill_lp (e : Evidence) : LP e.fill := by
  rcases e with ⟨t, f⟩
  cases t <;> cases f <;> simp [Evidence.fill, Evidence.gap, Evidence.glut, LP]

theorem below_fill (e : Evidence) : e.Below e.fill := by
  unfold Evidence.fill
  split
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  exact ⟨id, id⟩

theorem fill_eq (e : Evidence) (h : LP e) : e.fill = e := by
  have n : e ≠ .gap := by
    rintro rfl
    exact h.elim Bool.false_ne_true Bool.false_ne_true
  simp [Evidence.fill, n]

/-- The extra premises are indexed only by atoms of the conclusion. -/
def withConclusionEM (Γ : Premises α) (p : Formula α) : Premises α :=
  fun q => Γ q ∨ ∃ a, p.Occurs a ∧ q = .disj (.atom a) (.neg (.atom a))

theorem lp_iff_fde_with_conclusion_em (Γ : Premises α) (p : Formula α) :
    Entails LP Γ p ↔ Entails FDE (withConclusionEM Γ p) p := by
  constructor
  · intro h v m
    have a : Models LP Γ (Evidence.fill ∘ v) :=
      ⟨fun _ => fill_lp _, fun q t =>
        (eval_mono (fun i => below_fill (v i)) q).1 (m.holds _ (.inl t))⟩
    have e : eval (Evidence.fill ∘ v) p = eval v p := by
      apply eval_congr
      intro i t
      exact fill_eq _ ((holds_disj v (.atom i) (.neg (.atom i))).mp
        (m.holds _ (.inr ⟨i, t, rfl⟩)))
    unfold Holds
    rw [← e]
    exact h _ a
  intro h
  apply lp_iff_fde_with_excluded_middle.mpr
  apply h.weaken
  rintro _ (t | ⟨i, _, rfl⟩)
  · exact .inl t
  exact .inr ⟨i, rfl⟩

/-- The LP validity of the material internalization of a two-premise
inference tests its classical consequence. Compare the countermodels to
the LP sequents for explosion and material detachment. -/
theorem lp_material_pair_iff_classical_entails (p q r : Formula α) :
    Valid LP ((p.conj q).material r) ↔ Entails Bivalent (pair p q) r := by
  rw [lp_valid_iff_classical, valid_iff]
  constructor
  · intro h v m
    obtain ⟨a, b, c⟩ := models_pair_iff.mp m
    have k := ((bivalent_iff _).mp (eval_bivalent v (p.conj q) a)).2
    exact detach_of_consistent k ((holds_conj ..).mpr ⟨b, c⟩) (h v a)
  intro h v a
  apply (holds_material ..).mpr
  rcases ((bivalent_iff _).mp (eval_bivalent v (p.conj q) a)).1 with t | f
  · exact .inr (h v (models_pair_iff.mpr ⟨a, (holds_conj ..).mp t⟩))
  exact .inl f

end Philosophy.Logic.Bilateral
end
