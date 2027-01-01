module

import Philosophy.Logic.Studies.Ramification

namespace StudyRamification
open Philosophy.Logic.Studies.Ramification Body Argument

/- Two first-order quantifiers still yield order two. Replacing one
with a second-order quantifier raises the result to three. -/
example :
    let body := imp (test 0 x) (test 1 a)
    order (allPred 0 (allPred 0 body)) = 2 ∧
    order (allPred 1 (allPred 0 body)) = 3 :=
  ⟨rfl, rfl⟩

/- A nonconstant first-order predicate and its coextensive second-order
expression use the same kind of argument. -/
example :
    let F : Hierarchy Bool := uniform Eq
    let P := fun t : Bool => t = true
    let p := allPred 0 (imp (test 0 x) (test 1 x))
    denote F (fun _ => P) false p true ∧ ¬denote F (fun _ => P) false p false := by
  intro F P p
  have pred : F 1 P := by
    intro u v e
    exact iff_of_eq (congrArg P e)
  have h := (same_extension (F := F) (uniform_comprehension _) (fun _ _ _ => Iff.rfl)
    P pred false).2.2.2.2
  exact ⟨(h true).mp rfl, fun bad => Bool.noConfusion ((h false).mpr bad)⟩

/- Apply descent above the first two orders with the order gap intact. -/
example (u v : Bool) :
    let F := stratified (fun _ _ : Bool => True)
    Carries F 4 u v → Carries F 3 u v := by
  intro F
  exact (descend (F := F) (stratified_comprehension _) (fun _ _ _ _ => Iff.rfl)
    2 u v).2.2

/- The predicative test is weaker than Lean equality in this frame. -/
example : Carries (uniform (fun _ _ : Bool => True)) 1 false true ∧ false ≠ true :=
  ⟨fun _ h => (h false true trivial).mp, by decide⟩

end StudyRamification
