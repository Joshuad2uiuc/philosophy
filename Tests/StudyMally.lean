module

import Philosophy.Logic.Studies.Mally

namespace StudyMallyTests
open Philosophy.Logic.Studies.Mally

/-- A witnessed violation is incompatible with even three original laws. -/
example {d : Duty Bool} {u : Claim Bool} (i : I d) (iv : IV d u) (v : V d u) :
    ¬ (d punctual false ∧ late false) :=
  fun h => h.2 ((collapse i iv v punctual false).mpr h.1)

/-- Remove V. Even with III, every action can now be obligatory. -/
example :
    let d : Duty Bool := fun _ _ => True
    I d ∧ II d ∧ III d ∧ IV d (fun _ => True) ∧ d punctual false ∧ late false :=
  ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩, fun _ => trivial,
    trivial, overdue.2.1.1⟩

/-- With neither III nor IV, I, II and V allow an empty set of obligations. -/
example :
    let d : Duty Bool := fun _ _ => False
    I d ∧ II d ∧ V d (fun _ => True) ∧ late false ∧ ¬ d late false :=
  ⟨fun _ _ _ _ h => h.1, fun _ _ _ _ h => h.1, fun _ h => h trivial,
    overdue.2.1.1, fun h => h⟩

/-- A genuine consequence of punctual return survives in the repaired model. -/
example : library (fun y => ¬ late y) false :=
  overdue.1.1 (fun _ => True) punctual (fun y => ¬ late y)
    (fun _ hp hl => hl hp) false (fun _ => overdue.2.2.1.1) trivial

/-- Selection succeeds when each world is its own sole acceptable alternative. -/
example : III (ideal (fun x y : Bool => y = x)) := by
  apply (selection_iff (serial_amended (r := fun x y : Bool => y = x) (fun x => ⟨x, rfl⟩))).mpr
  intro p x
  exact ⟨fun hp _ hy => hy.symm ▸ hp, fun h => h x rfl⟩

end StudyMallyTests
