module

public import Philosophy.Arguments.Cogito.Reasoning

@[expose] public section
namespace Philosophy.Arguments.Cogito

/- Compare projected sets of observations in both directions.
These projections intentionally forget most of the structure. -/
namespace TemporalEvidence
open Cartesian Reasoning

-- Observe two bits at the second instant after an owned thought at the first.
def realizes (extra : Info PairSig) (existsLater thinksLater : Bool) : Prop :=
  ∃ b : Case PairSig, b.point.time = false ∧ own b ∧ major b ∧ extra b ∧
    (existsAt true b ↔ existsLater = true) ∧
    (Thinks b.scene b.point.world true b.point.center ↔ thinksLater = true)

theorem exact_pair (e t : Bool) : realizes mindAlwaysThinks e t ↔ e = t := by
  constructor
  · rintro ⟨b, _, _, law, mind, he, ht⟩
    have same := he.symm.trans (((thought_at_iff law mind true).symm).trans ht)
    cases e <;> cases t <;> simp_all
  · rintro rfl
    obtain ⟨law,mind,act,_,he,ht⟩ := survival_still_open.2 e
    exact ⟨continuation e,rfl,act,law,mind,he,ht⟩

theorem weak_pair (e t : Bool) :
    realizes (fun _ => True) e t ↔ (t = true → e = true) := by
  constructor
  · rintro ⟨b,_,_,law,_,he,ht⟩ h
    exact he.mp (law _ _ _ (ht.mpr h))
  · intro cond
    cases t with
    | true =>
      obtain ⟨law,_,act,_,he,ht⟩ := survival_still_open.2 true
      rw [cond rfl]
      exact ⟨continuation true,rfl,act,law,True.intro,he,ht⟩
    | false =>
      obtain ⟨law,act,_,no,he⟩ := silent_contrast.2 e
      exact ⟨silent e,rfl,act,law,True.intro,he,fun h => (no () h).elim,fun h => by cases h⟩

theorem persistence_only (e t : Bool) :
    realizes (fun b => mindAlwaysThinks b ∧ existsAt true b) e t ↔
    e = true ∧ t = true := by
  constructor
  · rintro ⟨b,_,_,law,⟨mind,later⟩,he,ht⟩
    exact ⟨he.mp later,ht.mp (mind _ later)⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨law,mind,act,_,he,ht⟩ := survival_still_open.2 true
    exact ⟨continuation true,rfl,act,law,⟨mind,he.mpr rfl⟩,he,ht⟩
end TemporalEvidence

end Philosophy.Arguments.Cogito
