module

import Philosophy.Logic.Studies.Relevance

namespace StudyRelevance
open Philosophy.Logic.Studies.Relevance

namespace Semilattice
open Relevant

example (A B : Bool → Prop) :
    arrow bits A (arrow bits (arrow bits A B) B) bits.zero :=
  (application_iff bits).mpr (by decide) A B

example (A B : Bool → Prop) :
    arrow bits (arrow bits A (arrow bits A B)) (arrow bits A B) bits.zero :=
  (contraction_iff bits (by decide)).mpr (by decide) A B

end Semilattice

namespace Information
open Connexive

def point : Frame Unit :=
  ⟨⟨()⟩, fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩

def gap : Claim point :=
  ⟨fun _ => False, fun _ => False, fun _ h => h, fun _ h => h⟩

/- C supports the denial even at a gap. In N4 there is no positive
evidence for the antecedent there. -/
example : Valid (deny (arrow gap (deny gap))) ∧ ¬Valid (deny (nelson gap (deny gap))) :=
  ⟨(theses gap gap).2.1, fun h => (h ()).1⟩

end Information
end StudyRelevance
