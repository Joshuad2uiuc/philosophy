module

import Philosophy.Logic.Studies.Knowledge

open Philosophy.Logic.Studies.Knowledge

-- Even though the children can pool their observations, there is
-- a live two-step path to a state with no mud.
example :
    distributed Mud.sees Mud.allScenes Mud.both Mud.actual ∧
    ¬common Mud.sees Mud.allScenes Mud.eitherDirty Mud.actual :=
  ⟨Mud.pooled.1, Mud.before_and_after.2.1⟩

-- A single muddy child would identify the mud immediately and
-- could not take part in the second round after joint silence.
example : Mud.parent (true,false) ∧ ¬Mud.silent Mud.parent (true,false) := by
  have h : Mud.parent (true,false) := ⟨trivial,.inl rfl⟩
  exact ⟨h, fun q => Bool.false_ne_true ((Mud.silence _).2.mp ⟨h,q⟩).2⟩
