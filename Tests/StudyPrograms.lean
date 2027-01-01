module

import Philosophy.Logic.Studies.Programs

/-! Client checks for preconditions and nondeterministic repetition. -/
namespace Tests.StudyPrograms
open Philosophy.Logic.Studies.Programs

open Vase.Move in
example :
    let s : Vase.State Nat := ⟨fun _ => True, fun i => i = 2⟩
    let action := Vase.perform (fun _ : Nat => False)
    let fixAfter := fun i => diamond (seq (action (drop i)) (action (repair i)))
      (fun t => ¬ t.broken i) s
    fixAfter 2 ∧ ¬ fixAfter 3 := by
  simp [Vase.drop_repair_iff]

open Letter in
example : ¬ diamond (choice (Star stamp) (Star post)) (fun s => s = .sent) .blank :=
  fun ⟨t, path, eq⟩ => mixed_rounds.1 t path eq

open Queue in
example :
    drain true ⟨4, 3⟩ ⟨0, 7⟩ ∧ drain false ⟨4, 3⟩ ⟨0, 7⟩ ∧
    repeats (seq (test pending) (round true)) ⟨4, 3⟩ ∧
    ¬ repeats (seq (test pending) (round false)) ⟨4, 3⟩ := by
  simp [drain_iff, stalls_iff, pending]

end Tests.StudyPrograms
