module

public import Philosophy.Examples.Paradox
public import Philosophy.Logic.Studies.Degrees

/-!
# Two questions about one parcel

K3, LP, FDE and the bivalent restriction share evaluation and positive
designation here. The first question tests validity. The second tests
consequence. See Docs/LogicExamples.md and Priest (1979), §V.

This comparison is our own. It identifies the admissible atomic values
only under this evaluator, with independent atoms and both classical values.
-/

@[expose] public section
namespace Philosophy.Examples.Parcel
open Philosophy.Logic.Bilateral
open Philosophy.Logic.Studies.Degrees (K3)
open Philosophy.Examples.Paradox.Parcel

/-- Must every assignment support north or its negation? -/
def Settled (D : Evidence → Prop) := Valid D (north.disj north.neg)

/-- After a north-or-south report and a negative north scan, is south supported? -/
def Located (D : Evidence → Prop) := Entails D reports south

def Ordinary (D : Evidence → Prop) :=
  D Evidence.trueOnly ∧ D Evidence.falseOnly

variable {D E : Evidence → Prop}

theorem feasible (d : Ordinary D) : Satisfiable D reports := by
  let w : Depot → Evidence
    | .north => .falseOnly
    | .south => .trueOnly
  refine ⟨w, models_pair_iff.mpr ⟨?_, (holds_disj ..).mpr (.inr rfl), rfl⟩⟩
  intro a
  cases a
  · exact d.2
  · exact d.1

/-- Only a gap can defeat the first inference. -/
theorem gap_test : Settled D ↔ ¬D Evidence.gap := by
  constructor
  · intro h gap
    have t := valid_iff.mp h (fun _ => Evidence.gap) (fun _ => gap)
    exact Bool.false_ne_true t
  intro ban
  apply valid_iff.mpr
  intro w ok
  apply (holds_disj ..).mpr
  have h := ok Depot.north
  change (w .north).positive = true ∨ (w .north).negative = true
  revert h
  generalize w .north = e
  rcases e with ⟨x,y⟩
  cases x <;> cases y <;> simp
  exact ban

/-- The second step fails exactly when a negative north scan can coexist
with a positive one. A gap at south by itself cannot spoil the step. -/
theorem glut_test (d : Ordinary D) : Located D ↔ ¬D Evidence.glut := by
  constructor
  · intro h g
    apply counterexample.fails
    apply h
    refine ⟨?_, counterexample.models.holds⟩
    intro a
    cases a
    · exact g
    · exact d.2
  intro ban w m
  obtain ⟨ok, choice, no⟩ := models_pair_iff.mp m
  apply ((holds_disj ..).mp choice).resolve_left
  intro yes
  have e : w .north = Evidence.glut := Evidence.mk.injEq .. |>.mpr ⟨yes,no⟩
  have ok' := ok .north
  exact ban (e ▸ ok')

/-- In this family two answers suffice to identify the atomic restriction.
Recovering membership from failure of a ban uses classical logic in Lean. -/
theorem identify (d : Ordinary D) (e : Ordinary E) :
    D = E ↔ ((Settled D ↔ Settled E) ∧ (Located D ↔ Located E)) := by
  classical
  rw [gap_test, gap_test, glut_test d, glut_test e]
  constructor
  · rintro rfl
    exact ⟨Iff.rfl, Iff.rfl⟩
  rintro ⟨g, b⟩
  funext x
  apply propext
  rcases x with ⟨p,n⟩
  cases p <;> cases n
  · simpa [Evidence.gap] using not_congr g
  · exact iff_of_true d.2 e.2
  · exact iff_of_true d.1 e.1
  · simpa [Evidence.glut] using not_congr b

theorem classical_answers : Settled Bivalent ∧ Located Bivalent := by
  rw [gap_test, glut_test (D := Bivalent) ⟨rfl, rfl⟩]
  unfold Bivalent
  decide

theorem lp_answers : Settled LP ∧ ¬ Located LP :=
  ⟨lp_excluded_middle north, counterexample.not_entails⟩

theorem k3_answers : ¬ Settled K3 ∧ Located K3 := by
  have ok : Ordinary K3 := by unfold Ordinary K3 Evidence.Consistent; decide
  rw [gap_test, glut_test ok]
  unfold K3 Evidence.Consistent
  decide

theorem fde_answers : ¬ Settled FDE ∧ ¬ Located FDE :=
  ⟨not_fde_excluded_middle north, fun h => lp_answers.2 (fde_to_lp h)⟩

end Philosophy.Examples.Parcel
end
