module

import Philosophy.Logic.Studies.Harmony

namespace Philosophy.Tests.StudyHarmony

open Philosophy.Logic.Studies.Harmony Formula

-- Two introductions and two projections. Normalization computes all the way
-- back to the actual left input, even if the other two inputs differ.
example {Γ : Formula → Prop} {p q r : Formula}
    (a : Derivation conjunction Γ p) (b : Derivation conjunction Γ q)
    (c : Derivation conjunction Γ r) :
    let pack : ∀ {x y}, Derivation conjunction Γ x → Derivation conjunction Γ y →
        Derivation conjunction Γ (join x y) := fun {_ _} u v =>
          .build (fun i _ => match i with | .left => u | .right => v)
    let safe := (normalization_criterion _).mp conjunction_harmony.1
    normalize safe (.project .left True.intro
      (.project .right True.intro (pack c (pack a b)))) = normalize safe a := by
  rfl

-- Expand an opaque assumption and read out the right side again.
example {Γ : Formula → Prop} {a b : Formula} (h : Γ (join a b)) :
    let safe := (normalization_criterion _).mp conjunction_harmony.1
    let d := Derivation.assumeF (r := conjunction) h
    normalize safe (.project .right True.intro (expand conjunction_harmony.2 d)) =
      normalize safe (.project .right True.intro d) := by
  rfl

-- Any target, including a compound, can be obtained from a single assumption.
example (q : Formula) : Derivation tonk (atomic (· = .left)) q :=
  runabout (Γ := atomic (· = .left)) (a := atom .left) (.assumeF rfl) q

example : ¬ Normalizes tonk := by
  intro h
  obtain ⟨d⟩ := tonk_detour.1
  exact tonk_detour.2 (h _ _ d)

example : ¬ Expands leftOnly := left_only_gap.2

end Philosophy.Tests.StudyHarmony
