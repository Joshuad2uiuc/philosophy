module

import Philosophy.Logic.Studies.Adaptive

namespace StudyAdaptiveTests
open Philosophy.Logic.Bilateral
open Philosophy.Logic.Studies.Adaptive
open Philosophy.Logic.Studies.MinimalLP

open Chain Atom in
-- The last link can be clean. The chain does not force a signal conflict.
example : ¬Forced reports [signal] ∧ Marked (Forced reports) [signal] := by
  refine ⟨?_, ⟨signal, by simp, (choices.risk signal).mpr (by simp [suspects])⟩⟩
  intro h
  obtain ⟨m, only⟩ := isolated power (by simp [suspects])
  obtain ⟨a, mem, g⟩ := h _ m
  exact Atom.noConfusion ((List.mem_singleton.mp mem).symm.trans ((only a).mp g))

open Equipment Reports Fault

-- Each independent route is licensed and each is marked for Reliability.
-- Every minimal model nevertheless satisfies the switch claim.
example : Line logs [sensor] (.atom switch) ∧ Line logs [battery] (.atom switch) ∧
    Marked (Forced logs) [sensor] ∧ Marked (Forced logs) [battery] ∧
    Consequence logs (.atom switch) ∧ ¬Follows logs (.atom switch) :=
  ⟨sensor_line, battery_line,
    ⟨sensor, by simp, (choices.risk sensor).mpr (by simp [suspects])⟩,
    ⟨battery, by simp, (choices.risk battery).mpr (by simp [suspects])⟩,
    two_routes.2.2.2.2⟩

-- The evidence narrows the unreliable set. The same valuation loses
-- reliability even though it still satisfies every updated premise.
example : Reliable logs combined ∧ Models LP update combined ∧
    ¬Reliable update combined ∧ ¬Entails LP update (.atom switch) := by
  obtain ⟨_, _, yes, _, counter⟩ := restored
  exact ⟨joint, counter.models, fun h => counter.fails (yes _ h), counter.not_entails⟩

example : Marked early [sensor] ∧ ¬Marked later [sensor] ∧ Marked later [battery] := by
  obtain ⟨_, _, _, first, second, third, _⟩ := rediscovery
  exact ⟨first, second, third⟩

end StudyAdaptiveTests
