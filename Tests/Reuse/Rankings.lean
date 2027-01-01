module

import Philosophy.Arguments.ParetianLiberal.Reconstruction
import Philosophy.Arguments.SocialChoice.Reconstruction

/-! # Comparing the ballot domains in the Arrow and Sen studies -/

namespace Reuse.Rankings
open Philosophy.Arguments ParetianLiberal.Reconstruction SocialChoice.Reconstruction.Ranking
open SocialChoice.Reconstruction (Ranking)

variable {I A : Type} {ties : Bool}

private theorem strict_part (r : Ranking A ties) : Strict r.over :=
  ⟨fun x h => h (r.refl x), fun _ _ _ => chain⟩

-- Both descriptions of a voter's ballot fit exactly when ties are allowed.
example (p : Profile I A) :
    Ordered p ↔ ∃ votes : I → Ranking A true, ∀ i, p i = (votes i).over := by
  classical
  constructor
  · intro ok
    let votes (i : I) : Ranking A true := {
      ge := fun x y => ¬ p i y x
      refl := (ok i).1.1
      trans := fun h k => (ok i).2 _ _ _ k h
      total := by
        intro x y
        by_cases h : p i y x
        · exact Or.inr (fun h' => (ok i).1.1 y ((ok i).1.2 _ _ _ h h'))
        · exact Or.inl h
      antisymm := fun contra => Bool.noConfusion contra
    }
    refine ⟨votes, fun i => ?_⟩
    funext x y
    exact propext ⟨fun h hn => hn h, Classical.byContradiction⟩
  · rintro ⟨votes, h⟩ i
    rw [h i]
    refine ⟨strict_part _, fun x y z xy yz => ?_⟩
    rw [← weak_iff_not_over (votes i) z x]
    exact (votes i).trans (((votes i).weak_iff_not_over z y).mpr yz)
      (((votes i).weak_iff_not_over y x).mpr xy)

-- Sen only requires social choice from every nonempty finite menu.
example (r : Ranking A ties) : Chooses r.over := has_choice (strict_part r)

-- One comparison and an isolated alternative suffice to separate the two output tests.
private def singlePair (x y : Option Bool) : Prop := x = some true ∧ y = some false

example : Chooses singlePair ∧ ¬ ∃ r : Ranking (Option Bool) true, singlePair = r.over := by
  constructor
  · apply has_choice
    constructor
    · intro x h
      cases h.1.symm.trans h.2
    · intro _ _ _ h k
      cases h.2.symm.trans k.1
  · rintro ⟨r, e⟩
    have a : r.ge (some false) none :=
      (r.weak_iff_not_over _ _).mpr (by rw [← e]; intro h; cases h.1)
    have b : r.ge none (some true) :=
      (r.weak_iff_not_over _ _).mpr (by rw [← e]; intro h; cases h.2)
    have h : r.over (some true) (some false) := by rw [← e]; exact ⟨rfl, rfl⟩
    exact h (r.trans a b)

end Reuse.Rankings
