module

import Philosophy.Examples.Information

namespace InformationExamplesTests
open Philosophy.Examples.Information
open Philosophy.Logic.Bilateral

section
open Catalogue

/- A shelf answer alone suffices. Answering every other question still
leaves the missing comparison open. -/
example : Entails FDE (covered (· = .onShelf)) (matchReport.conj mismatch) :=
  (repair_iff _).mpr rfl

example : ¬Entails FDE (covered (· ≠ .onShelf)) (matchReport.conj mismatch) :=
  fun h => (repair_iff _).mp h rfl

example : Satisfiable FDE reports ∧ ¬Entails FDE reports matchReport ∧
    ¬Entails FDE (covered (fun _ => True)) donated :=
  ⟨missing_check.1.satisfiable, missing_check.1.not_entails, no_explosion _⟩

end

section
open Dispatch

def departureReports (i : Bool) :=
  if i then platform .departed else conductor .departed

example : merge (departureReports false) (departureReports true) ≠
    eval departureReports (.disj (.atom false) (.atom true)) :=
  fun h => Bool.false_ne_true ((merge_eq_disjunction_iff _).mp h)

/- Disagreement on the positive component alone is compatible with equality. -/
example :
    let v : Bool → Evidence := fun i => if i then .trueOnly else .gap
    merge (v false) (v true) = eval v (.disj (.atom false) (.atom true)) := by
  intro v
  exact (merge_eq_disjunction_iff v).mpr rfl

example : (merge (conductor .departed) (platform .departed)).neg =
    merge (conductor .departed).neg (platform .departed).neg :=
  (negation ..).1

example :
    let separate := merge (eval conductor departureOnGreen) (eval platform departureOnGreen)
    let together := eval (pool conductor platform) departureOnGreen
    separate.Below together ∧ ¬together.Below separate :=
  ⟨preservation .., fun h => Bool.false_ne_true (h.1 rfl)⟩

end

section
open SeaBattle

example : Entails FDE (fun p => p = lookout) (em either) ∧
    ¬Entails FDE (pair lookout (em either)) (em battle) :=
  ⟨from_log, open_future.not_entails⟩

example : Holds (forecast .trueOnly) (em battle) ∧
    Holds (forecast .falseOnly) (em battle) ∧
    Holds (forecast .glut) (em battle) ∧ ¬Holds (forecast .gap) (em battle) :=
  ⟨(forecast_iff _).mpr (by decide), (forecast_iff _).mpr (by decide),
    (forecast_iff _).mpr (by decide), open_future.fails⟩

example : eval (forecast .gap) either = .trueOnly ∧
    eval (forecast .gap) (lookout.conj battle) = .gap :=
  ⟨(compound _).1, conjunction _⟩

end
end InformationExamplesTests
