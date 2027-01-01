module

public import Philosophy.Arguments.Sorites.Readings
public import Philosophy.Arguments.Sorites.Comparison

/-!
# The sorites — Where does the heap end?

A noticed comparison protects a pair only under the stated practical constraint.
-/

@[expose] public section
namespace Philosophy.Arguments.Sorites

namespace Revision
open Comparison

structure Estimate where
  live : Bool
  cost : Nat
  benefit : Nat
def avoid (p : Estimate) := p.live && decide (p.benefit < p.cost)
def adapt (p : Estimate) : Rule :=
  ⟨fun s _ => s = true ∧ avoid p = true,salient.transition⟩
def scoop : Estimate := ⟨true,3,1⟩
def meter : Estimate := ⟨true,1,3⟩
def privateStep (r : Rule) (_ : Estimate) := warrants r true false

theorem inherited (p : Estimate) :
    privateStep salient p ∧ ¬privateStep accepted p := by
  simp [privateStep,local_iff,salient,accepted]
theorem revised (p : Estimate) :
    warrants (adapt p) true false ↔ p.live = true ∧ p.benefit < p.cost := by
  rw [local_iff]
  simp [adapt,avoid]
theorem test :
    warrants (adapt scoop) true false ∧ ¬warrants (adapt meter) true false :=
  ⟨(revised _).mpr ⟨rfl,by decide⟩,fun h => Nat.not_lt_of_ge (by decide) ((revised _).mp h).2⟩
theorem boundary (p : Estimate) :
    (∃ c, c < 3 ∧ allow (adapt p) true false c 1 ∧ ¬ heap c 1 ∧ ¬ heap c 2) ∧
    (allow (adapt p) true false 1 1 ∧ ¬ heap 1 1 ∧ heap 1 2 ↔ avoid p = false) := by
  refine ⟨⟨2, possible _ _ _⟩,?_⟩
  simp [allow,heap,adapt]
theorem old_rule (p : Estimate) (h : avoid p = true) : adapt p = salient := by
  simp [adapt,salient,h]
theorem sequence_rules (p : Estimate) :
    ¬ reuse (adapt p) ∧ carry (adapt p) ∧ once ∧ ¬ many (adapt p) :=
  moving _ trivial trivial

def protectedAt (seriesOf : Nat → Estimate) (i : Nat) := avoid (seriesOf i) = true
theorem simultaneous (seriesOf : Nat → Estimate) (n : Nat) :
    (∃ c, c < n ∧ respects (protectedAt seriesOf) c) ↔
    ∃ i, i < n ∧ ((seriesOf i).live = false ∨ (seriesOf i).cost ≤ (seriesOf i).benefit) := by
  rw [common_time]
  simp [protectedAt,avoid]
  grind

def interests (p : Estimate) : Rule :=
  ⟨fun _ _ => avoid p = true,salient.transition⟩
theorem attention (p : Estimate) (a : Bool) :
    (warrants (adapt p) true a ↔ warrants (interests p) true a) ∧
    (warrants (interests p) false a ↔ avoid p = true) ∧
    ¬ warrants (adapt p) false a := by
  simp [local_iff,adapt,interests]

def required (p : Nat → Estimate) (seen : Nat → Bool) (i : Nat) :=
  (adapt (p i)).grounds (seen i) false
theorem total_focus (p : Nat → Estimate) : required p (fun _ => true) = protectedAt p := by
  funext i
  simp [required,adapt,protectedAt]
theorem attention_cost :
    ¬ (∃ c, c < 3 ∧ respects (required (fun _ => scoop) (fun _ => true)) c) ∧
    (∃ c, c < 3 ∧ respects (required (fun _ => scoop) (fun i => decide (i ≠ 1))) c) := by
  rw [total_focus,simultaneous]
  refine ⟨by simp [scoop],1,by decide,?_⟩
  rw [admissible]
  simp [required,adapt]

end Revision

end Philosophy.Arguments.Sorites
end
