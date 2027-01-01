module

public import Philosophy.Arguments.Ontological.Guards

@[expose] public section
namespace Philosophy.Arguments.Ontological

namespace Coverage
open ScottKB ScottKB.Varying ScottKB.Admissible PropertyRanges Guards
variable {W I J : Type}

theorem coverage (R : Access W) (a : W → I) (H : J → Property W I)
    (fixed : ∀ j, Along R a (H j)) :
    (∀ s, (∀ j, Along R a (mask (H j) s)) → stable R s) ↔
    ∀ w v, R w v → w ≠ v → ∃ j, H j (a w) w := by
  constructor
  · intro agree w v e ne
    apply Classical.byContradiction
    intro missing
    have tests : ∀ j, Along R a (mask (H j) (fun u => w = u)) := by
      intro j u t _
      constructor
      · rintro ⟨h,rfl⟩
        exact (missing ⟨j,h⟩).elim
      · rintro ⟨h,rfl⟩
        exact (missing ⟨j,h⟩).elim
    exact ne ((agree _ tests w v e).mp rfl)
  · intro cover s ok w v e
    by_cases eq : w = v
    · subst v
      exact Iff.rfl
    obtain ⟨j,h⟩ := cover w v e eq
    exact ⟨fun x => ((ok j w v e).mp ⟨h,x⟩).2,
      fun y => ((ok j w v e).mpr ⟨(fixed j w v e).mp h,y⟩).2⟩

end Coverage

end Philosophy.Arguments.Ontological
