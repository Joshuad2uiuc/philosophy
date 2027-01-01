module

import Philosophy.Logic.Studies.Dialogue

namespace Philosophy.Tests.StudyDialogue

open Philosophy.Logic.Studies.Dialogue Evaluation Debate

-- Even a blind reply works when one answer covers both inputs.
example : BlindWin (fun x y => x = false ∨ y = true) :=
  (blind_iff_common_reply _).mpr ⟨true, fun _ => .inr rfl⟩

-- Equality fails under the same observation constraint.
example : ¬ BlindWin Eq := hidden_match.2.1

-- The conjunction offers the atoms 2 and 3.
def offer (side : Bool) := if side then 3 else 2

example : Win true offer none (.pair 3 2) :=
  (wait_to_query offer (by decide)).1

example : ¬ Win true offer none (.pair 2 5) ∧ Win false offer none (.pair 2 5) :=
  fresh_conjunct offer 5 (by decide)

end Philosophy.Tests.StudyDialogue
