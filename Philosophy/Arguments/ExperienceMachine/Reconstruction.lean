module

public import Std
import Philosophy.Logic.Observation.Basic

/-!
# Nozick — The experience machine

Does declining a simulated life reveal that actually doing something matters, or could the same
person also decline to leave the machine?
-/

@[expose] public section
namespace Philosophy.Arguments.ExperienceMachine

namespace Reconstruction

variable {Life Feel : Type}

/-- A weak comparison, with the preferable life on the left.
    No completeness assumption is needed. -/
structure Outlook (Life : Type) where
  ranks : Life → Life → Prop
  refl : ∀ x, ranks x x
  trans : ∀ {x y z}, ranks x y → ranks y z → ranks x z

def Strict (v : Outlook Life) (x y : Life) : Prop :=
  v.ranks x y ∧ ¬ v.ranks y x

def ExperienceOnly (v : Outlook Life) (trace : Life → Feel) : Prop :=
  ∃ r : Feel → Feel → Prop, ∀ x y, v.ranks x y ↔ r (trace x) (trace y)

/-- The converse builds a comparison on traces, even when some are not realized. -/
theorem trace_criterion (v : Outlook Life) (trace : Life → Feel) :
    ExperienceOnly v trace ↔ ∀ x y, trace x = trace y → v.ranks x y := by
  constructor
  · rintro ⟨r, h⟩ x y same
    apply (h x y).mpr
    rw [← same]
    exact (h x x).mp (v.refl x)
  · intro h
    -- Descend the comparison along the two traces together.
    have desc : Logic.Observation.Descends (fun z : Life × Life => (trace z.1, trace z.2))
        (fun z => v.ranks z.1 z.2) := by
      apply (Logic.Observation.descends_iff_preserved _ _).mpr
      intro x y eq pref
      exact v.trans (h _ _ (congrArg Prod.fst eq).symm)
        (v.trans pref (h _ _ (congrArg Prod.snd eq)))
    obtain ⟨r, correct⟩ := desc
    exact ⟨fun x y => r (x, y), fun x y => correct (x, y)⟩

theorem duplicate (v : Outlook Life) (trace : Life → Feel) {live plug : Life}
    (same : trace live = trace plug) (judgment : Strict v live plug) :
    ¬ ExperienceOnly v trace := by
  intro only
  exact judgment.2 ((trace_criterion v trace).mp only plug live same.symm)

/-- Testing every life against its own simulator is conclusive if the simulator
    uses the same canonical realization for the same trace. -/
theorem simulation_test (v : Outlook Life) (trace : Life → Feel) (machine : Feel → Life)
    (accurate : ∀ x, trace (machine (trace x)) = trace x) :
    ExperienceOnly v trace ↔
      ∀ x, v.ranks x (machine (trace x)) ∧ v.ranks (machine (trace x)) x := by
  rw [trace_criterion]
  constructor
  · exact fun h x => ⟨h _ _ (accurate x).symm, h _ _ (accurate x)⟩
  · intro h x y same
    have left := (h x).1
    rw [same] at left
    exact v.trans left (h y).2

def byScore (score : Life → Int) : Outlook Life where
  ranks x y := score y ≤ score x
  refl _ := Int.le_refl _
  trans h g := Int.le_trans g h

theorem score_strict (score : Life → Int) (x y : Life) :
    Strict (byScore score) x y ↔ score y < score x := by
  change (score y ≤ score x ∧ ¬ score x ≤ score y) ↔ _
  omega

/-- Reported margin in favor of real life, holding the two possible futures fixed.
    A nonnegative bonus for one's current arrangement distorts choice. -/
def margin (score : Life → Int) (live plug : Life) (bonus : Int) (inTank : Bool) : Int :=
  score live - score plug + if inTank then -bonus else bonus

theorem refusal_fits_any_ranking (score : Life → Int) (live plug : Life) :
    ∃ bonus : Int, 0 ≤ bonus ∧ 0 < margin score live plug bonus false ∧
      margin score live plug bonus true < 0 := by
  let d := score live - score plug
  refine ⟨max d (-d) + 1, ?_⟩
  simp only [margin, d, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Even unequal nonnegative bonuses cannot explain switching *out* of the tank
    by strict preference when the intrinsic ordering ties the two lives. -/
theorem reverse_switch (score : Life → Int) (trace : Life → Feel)
    (live plug : Life) (same : trace live = trace plug)
    (bonus : Int) (nonneg : 0 ≤ bonus) (choice : 0 < margin score live plug bonus true) :
    ¬ ExperienceOnly (byScore score) trace := by
  apply duplicate _ _ same
  rw [score_strict]
  simp [margin] at choice
  omega

/-- With just one controlled positive response, the sharp test on a known
    upper bound on the bonus is whether the reported advantage exceeds it. -/
theorem identification (advantage bound : Int) (hb : 0 ≤ bound) :
    (∀ live tank b : Int, 0 ≤ b → b ≤ bound →
      live - tank + b = advantage → tank < live) ↔ bound < advantage := by
  constructor
  · intro h
    have := h (advantage-bound) 0 bound hb (Int.le_refl _) (by omega)
    omega
  · intro h live tank b _ _ _
    omega

theorem paired_margins (score : Life → Int) (live plug : Life) (bonus : Int) :
    Strict (byScore score) live plug ↔
    0 < margin score live plug bonus false + margin score live plug bonus true := by
  rw [score_strict]
  simp only [margin, Bool.false_eq_true, ↓reduceIte]
  omega

/-- A novelist, a mere simulation, a transformed person with the character
    but no book, and a machine that produces a book without her writing it. -/
inductive Career | novelist | tank | transformed | produced
  deriving DecidableEq

def wrote : Career → Bool
  | .novelist => true
  | _ => false

def character : Career → Bool
  | .novelist | .transformed => true
  | _ => false

def book : Career → Bool
  | .novelist | .produced => true
  | _ => false

def felt (_ : Career) : Nat := 10

def care (f : Career → Bool) (x : Career) : Int := if f x then 11 else 10

open Career

theorem original_underdetermines :
    (∀ f ∈ [wrote, character, book], Strict (byScore (care f)) novelist tank) ∧
    Strict (byScore (care wrote)) novelist transformed ∧
    ¬ Strict (byScore (care character)) novelist transformed ∧
    Strict (byScore (care wrote)) novelist produced ∧
    ¬ Strict (byScore (care book)) novelist produced ∧
    ¬ ExperienceOnly (byScore (care wrote)) felt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rw [score_strict] <;> decide
  · rw [score_strict]; decide
  · rw [score_strict]; decide
  · rw [score_strict]; decide
  · rw [score_strict]; decide
  · exact duplicate _ _ (show felt novelist = felt tank from rfl)
      ((score_strict _ _ _).mpr (by decide))

theorem inertia_only :
    ExperienceOnly (byScore (fun _ : Career => 10)) felt ∧
    0 < margin (fun _ => 10) novelist tank 1 false ∧
    margin (fun _ => 10) novelist tank 1 true < 0 := by
  exact ⟨(trace_criterion _ _).mpr (fun _ _ _ => Int.le_refl _), by decide, by decide⟩

end Reconstruction

end Philosophy.Arguments.ExperienceMachine
end
