module

public import Philosophy.Arguments.AlternativePossibilities.Readings
public import Philosophy.Arguments.AlternativePossibilities.Comparison

/-!
# Frankfurt — Responsibility without alternatives

Supply current grounds and competence when testing the requirement on direct blame. Keep
earlier contribution separate.
-/

@[expose] public section
namespace Philosophy.Arguments.AlternativePossibilities

namespace Revision
open Comparison

open Reconstruction Standard
structure Attribution where
  earlierFault : Bool
  foreseenLink : Bool
  capacity : Bool
  localBasis : Bool

def traced (a : Attribution) := a.earlierFault && a.foreseenLink
def direct (a : Attribution) := a.capacity && a.localBasis
def anyCredit (a : Attribution) := traced a || direct a
def situation (able : Bool) : Attribution := ⟨true,true,able,able⟩
def old (m : Standard) (a : Attribution) := witness m [blush] (anyCredit a)
def now (m : Standard) (a : Attribution) (rs : List Route) := witness m rs (direct a)
theorem inherited (m : Standard) :
    old m (situation true) = true ∧ old m (situation false) = true ∧
    witness m [refusal] (situation false).earlierFault = false :=
  ⟨(common m).1,(common m).1,(common m).2.1⟩

theorem compare (m : Standard) :
    now m (situation true) [blush] = true ∧ now m (situation false) [blush] = false ∧
    traced (situation true) = true ∧ traced (situation false) = true :=
  ⟨(common m).1,(common m).2.2.1,rfl,rfl⟩

theorem diagnosis (m : Standard) (a : Attribution) (rs : List Route) :
    (witness m rs (anyCredit a) = true ∧ now m a rs = false) ↔
      traced a = true ∧ direct a = false ∧ ∀ r ∈ rs, counts m rs r = false := by
  simp [now,witness,anyCredit,List.any_eq_true]
  grind

theorem return_case (m : Standard) (rs : List Route) (fault risk credit : Bool) :
    now m ⟨fault,risk,true,credit⟩ rs = witness m rs credit :=
  rfl

theorem transport (a : Attribution) (m : Standard) (rs : List Route) :
    now m a rs = true ↔
      blame (direct a) (twoMoves.trace id .before ⟨false,()⟩) = true ∧
      ∀ r ∈ rs, counts m rs r = false :=
  transfer twoMoves id .before ⟨false,()⟩ timing.2.2.1 rfl m rs _

theorem mixed (m : Standard) :
    let unclear := Attribution.mk true true true false
    let compromised := Attribution.mk true true false true
    now m unclear [blush] = false ∧ now m compromised [blush] = false ∧
    old m unclear = true ∧ old m compromised = true ∧
    now m (situation true) [refusal] = false :=
  ⟨(common m).2.2.1,(common m).2.2.1,(common m).1,(common m).1,(common m).2.1⟩

theorem attention :
    now escape (situation true) [attend] = true ∧
    now attempt (situation true) [attend] = false ∧
    now escape (situation false) [attend] = false ∧
    now attempt (situation false) [attend] = false :=
  ⟨exempt.2.2.1,doing_best.2.2.1,rfl,rfl⟩

theorem pressure (m : Standard) (a : Attribution) (rs : List Route) :
    now m {a with foreseenLink := false} rs = now m a rs ∧
    traced {a with foreseenLink := false} = false ∧
    now m ⟨false,false,true,true⟩ [blush] = true ∧
    witness m [refusal] false = false ∧
    old m ⟨true,false,false,false⟩ = false ∧
    witness m [refusal] true = false :=
  ⟨rfl, by simp [traced],(common m).1,rfl,(common m).2.2.1,(common m).2.1⟩

end Revision

end Philosophy.Arguments.AlternativePossibilities
end
