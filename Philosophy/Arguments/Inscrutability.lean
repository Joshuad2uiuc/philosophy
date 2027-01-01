module

public import Philosophy.Arguments.Inscrutability.Readings
public import Philosophy.Arguments.Inscrutability.Comparison

/-!
# Quine — Inscrutability of reference

Require exact fit after omitting marked private trials only when another informant or session
supplies an unmarked response to the same stimulation.
-/

@[expose] public section
namespace Philosophy.Arguments.Inscrutability

namespace Revision

open Comparison Reconstruction

variable {I : Type}
structure Panel (I : Type) where
  actual : I → Bool
  recent : I → Prop
  stimulus : I → Nat

def matched (p : Panel I) (i : I) :=
  ∃ j, ¬ p.recent j ∧ p.stimulus j = p.stimulus i
def retain (p : Panel I) (i : I) := ¬ (p.recent i ∧ matched p i)
def fit (p : Panel I) (ask : I → Prop) (answer : Nat → Bool) :=
  ∀ i, ask i → p.actual i = answer (p.stimulus i)
def every (_ : I) := True

def eligible (r : Ranking) (m : Manual Part) (x : Grade) (l : List Grade)
    (p : Panel I) (ask : I → Prop) (a : Nat → Bool) :=
  keep r m x l ∧ fit p ask a

def glimpse : Panel Bool := ⟨id,fun i => i = true,fun _ => 0⟩
def fly : Panel Bool := ⟨fun _ => true,fun _ => False,fun _ => 1⟩
def withhold (_ : Nat) := false

theorem raw (r : Ranking) (x : Grade) :
    ¬ eligible r groupedParts x [x] glimpse every withhold ∧
    ¬ eligible r groupedParts x [x] fly every withhold := by
  constructor <;> intro h <;> have e : true = false := h.2 true trivial <;> contradiction

theorem revised (x : Grade) :
    eligible ordinal groupedParts x [x] glimpse (retain glimpse) withhold ∧
    ¬ eligible ordinal groupedParts x [x] fly (retain fly) withhold := by
  refine ⟨⟨(group x).2.2,?_⟩,?_⟩
  · intro i k
    cases i
    · rfl
    · exact False.elim (k ⟨rfl,false,(by intro h; cases h),rfl⟩)
  · intro k
    have e : true = false := k.2 true (fun h => h.1)
    contradiction

theorem ranking (p : Panel I) (a : Nat → Bool) (x : Grade) (l : List Grade) :
    eligible ordinal groupedParts x l p (retain p) a ↔
    efficient x l ∧ fit p (retain p) a := by
  unfold eligible keep
  rw [representation]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨rabbit_test.1,h.1⟩,h.2⟩⟩

theorem coverage (p : Panel I) (i : I) :
    ∃ j, retain p j ∧ p.stimulus j = p.stimulus i := by
  by_cases k : retain p i
  · exact ⟨i,k,rfl⟩
  · unfold retain at k
    obtain ⟨_,j,no,t⟩ := Classical.byContradiction k
    exact ⟨j,fun h => no h.1,t⟩

theorem unique (p : Panel I) (f g : Nat → Bool) (a : fit p (retain p) f)
    (b : fit p (retain p) g) (i : I) :
    f (p.stimulus i) = g (p.stimulus i) := by
  obtain ⟨j,t,q⟩ := coverage p i
  rw [← q,← a _ t,b _ t]

theorem unchanged (m : Manual Part) (x : Grade) (l : List Grade) (r : Ranking)
    (p : Panel I) (a : Nat → Bool) (fits : fit p every a) :
    eligible r m x l p (retain p) a ↔ keep r m x l :=
  ⟨And.left,fun k => ⟨k,fun i _ => fits i trivial⟩⟩

theorem shared (p : Panel I) (i : I)
    (fixed : ∀ j, p.stimulus j = p.stimulus i → p.actual j = true) :
    ¬ fit p (retain p) withhold := by
  obtain ⟨j,t,e⟩ := coverage p i
  intro h
  exact Bool.false_ne_true ((h j t).symm.trans (fixed j e))

def unmatched : Panel Bool := ⟨id,fun b => b = true,fun b => if b then 1 else 0⟩

theorem marked :
    ¬ fit unmatched (retain unmatched) withhold ∧
    ¬ fit {fly with recent := fun b => b = true}
      (retain {fly with recent := fun b => b = true}) withhold := by
  refine ⟨shared _ true ?_,shared _ true (fun _ _ => rfl)⟩
  simp [unmatched]

end Revision

end Philosophy.Arguments.Inscrutability
end
