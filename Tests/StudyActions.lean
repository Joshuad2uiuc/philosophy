module

import Philosophy.Logic.Studies.Actions

namespace ActionTests
open Philosophy.Logic.Studies.Knowledge Philosophy.Logic.Studies.Actions
open Message Agent Event

def wet : Claim Bool := (· = true)
def ignorantReport : Statement Bool := moore initial reader wet

/-- The message reports real ignorance in the old model. The reader
knows the weather once the event takes place. -/
example :
    domain (broadcast (A := Agent) ignorantReport) allWorlds (true, ()) ∧
    actionBox initial (broadcast ignorantReport) () (.modal reader (.fact wet)) allWorlds true := by
  have h := public_restriction initial ignorantReport allWorlds (.modal reader (.fact wet)) true
  exact ⟨h.1.mpr ⟨trivial, rfl, fun k => Bool.false_ne_true (k false trivial trivial)⟩,
    h.2.mpr (fun pre => (moore_fails initial reader wet allWorlds true pre).1)⟩

/-- A false news item does not create a surviving point. Its box is vacuous. -/
example :
    ¬domain (broadcast (A := Agent) (fun _ => wet)) allWorlds (false, ()) ∧
    actionBox initial (broadcast (fun _ => wet)) () (.modal reader (.fact wet)) allWorlds false :=
  ⟨fun h => Bool.false_ne_true h.2, fun h => False.elim (Bool.false_ne_true h)⟩

/-- Keeping the same true report, the outsider correctly recognizes
that the reader can tell the weather only in the semi-private case. -/
example :
    accepts (semi wet) outsider (informed (semi wet) reader wet) (true, report) ∧
    ¬accepts (secret wet) outsider (informed (secret wet) reader wet) (true, report) :=
  ⟨(semi_private wet true false rfl Bool.false_ne_true).2.2.2.1,
    (completely_private wet true false rfl Bool.false_ne_true).2.2.2.2.1⟩

/-- The same contrast in the formula language. Knowing whether a claim
holds differs from knowing that it holds. -/
def decided : Formula Agent Bool := .neg (.conj (.neg (.modal reader (.fact wet)))
    (.neg (.modal reader (.neg (.fact wet)))))

example :
    actionBox initial (semi wet) report (.modal outsider decided) allWorlds true ∧
    ¬actionBox initial (secret wet) report (.modal outsider decided) allWorlds true := by
  constructor
  · intro _ t _ _ h
    exact (semi_informed wet t).elim h.1 h.2
  · intro h
    have k := h rfl (false, other) ⟨trivial, trivial⟩ ⟨trivial, rfl⟩
    have no := dummy_ignorance wet true false rfl Bool.false_ne_true false
    exact k ⟨fun b => no (.inl b), fun b => no (.inr b)⟩

end ActionTests
