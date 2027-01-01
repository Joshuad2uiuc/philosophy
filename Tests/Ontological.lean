module

import Philosophy.Arguments.Ontological.All

namespace Philosophy.Tests.Ontological
open Philosophy.Arguments.Ontological.ScottKB

-- Each world has a witness. No individual is a witness at every world.
example : ∀ w, ∃ x, G (pointed (fun b : Bool => b)) x w :=
  godlike_exists two_world_model.1 two_world_model.2.1

example : ¬ ∃ x, ∀ w, G (pointed (fun b : Bool => b)) x w :=
  two_world_model.2.2

-- Dropping symmetry can invalidate even the claim of a witness everywhere.
open Philosophy.Arguments.Ontological.ScottKB.Tests

example : Scott directed anchor ∧ ¬ valid (ex (G anchor)) :=
  ⟨omit_b.1, omit_b.2.2.2.2.2.1⟩

end Philosophy.Tests.Ontological
