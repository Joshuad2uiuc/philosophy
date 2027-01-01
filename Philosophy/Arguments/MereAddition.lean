module

public import Philosophy.Arguments.MereAddition.Readings
public import Philosophy.Arguments.MereAddition.Comparison

/-!
# Parfit — Mere addition and the repugnant conclusion

Preserve the fixed-number diminishing-marginal argument at certainty. When the question
concerns personal prospects, compare the mean for each identified individual before applying
priority.
-/

@[expose] public section
namespace Philosophy.Arguments.MereAddition

namespace Revision
open Comparison

-- Same individuals occupy the same positions in the record in each branch.
-- The field called low need not record the poorer person.
structure Prospect where
  heads : World
  tails : World

def sure (w : World) : Prospect := ⟨w,w⟩
def swap (w : World) : World := {w with low := w.high, high := w.low}
def rotate (w : World) : Prospect := ⟨w,swap w⟩
def exactMeans (p : Prospect) :=
  (p.heads.low + p.tails.low) % 2 = 0 ∧
  (p.heads.high + p.tails.high) % 2 = 0 ∧ p.heads.other = p.tails.other
def mean (p : Prospect) : World :=
  {p.heads with low := (p.heads.low + p.tails.low)/2, high := (p.heads.high + p.tails.high)/2}

def realized (r : Rule) (p q : Prospect) :=
  r p.heads q.heads ∧ r p.tails q.tails
def prospective (r : Rule) (p q : Prospect) :=
  exactMeans p ∧ exactMeans q ∧ r (mean p) (mean q)

theorem returns (r : Rule) (x y : World) :
    (prospective r (sure x) (sure y) ↔ r x y) ∧
    (realized r (sure x) (sure y) ↔ r x y) := by
  have valid (w : World) : exactMeans (sure w) := by
    simp [exactMeans,sure]; omega
  have identical (w : World) : mean (sure w) = w := by
    cases w; simp [mean,sure]; omega
  constructor
  · simp [prospective,identical,valid]
  · simp [realized,sure]

theorem exchange (x : World) (f : Nat → Nat) :
    value f (swap x) = value f x ∧ prod (swap x) = prod x := by
  simp [value,prod,people,swap,Nat.add_left_comm,Nat.mul_left_comm]

def earlier := two 2 4
def proposed := sure (two 3 3)
theorem branches :
    realized allScales (sure earlier) proposed ∧
    realized allScales (rotate earlier) proposed ∧
    realized (ranks prod) (sure earlier) proposed ∧
    realized (ranks prod) (rotate earlier) proposed := by
  have p : allScales earlier (two 3 3) := transfers 2 [] (by decide)
  have h : allScales (swap earlier) (two 3 3) := by
    intro f e
    rw [(exchange earlier f).1]
    exact p _ e
  exact ⟨⟨p,p⟩,⟨p,h⟩,by unfold realized ranks; decide,by unfold realized ranks; decide⟩

theorem test :
    prospective allScales (sure earlier) proposed ∧
    exactMeans (rotate earlier) ∧ mean (rotate earlier) = mean proposed ∧
    ¬ prospective allScales (rotate earlier) proposed := by
  refine ⟨(returns allScales earlier (two 3 3)).1.mpr (transfers 2 [] (by decide)),
    ⟨rfl,rfl,rfl⟩,rfl,?_⟩
  intro h
  exact Nat.lt_irrefl _ (h.2.2 weakPriority eligible)

theorem whole_family (x : Nat) (c : List Nat) (h : x + 1 < 400) :
    let base := two x (x+2) c
    let target := sure (two (x+1) (x+1) c)
    realized allScales (rotate base) target ∧
      ¬ prospective allScales (rotate base) target := by
  dsimp only
  have t := transfers x c h
  refine ⟨⟨t,?_⟩,?_⟩
  · intro f s
    change value f (swap (two x (x+2) c)) < _
    rw [(exchange _ f).1]
    exact t f s
  · intro e
    have same : mean (rotate (two x (x+2) c)) = mean (sure (two (x+1) (x+1) c)) := by
      simp [mean,rotate,swap,two,sure]
      omega
    have bad := e.2.2 weakPriority eligible
    rw [same] at bad
    exact Nat.lt_irrefl _ bad

-- Double welfare units to represent half-unit means exactly.
def greaves := rotate (two 50 96)
def level := sure (two 72 72)
theorem tension :
    prospective allScales level greaves ∧
    realized (ranks prod) greaves level ∧
    mean greaves = two 73 73 ∧ mean level = two 72 72 := by
  refine ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,?_⟩,by unfold realized ranks; decide,rfl,rfl⟩
  intro f s
  change value f (two 72 72) < value f (two 73 73)
  have h : f 72 < f 73 := s.1 72 (by decide)
  simp [value,people,two]
  omega

theorem disagreement :
    realized (ranks prod) greaves level ∧ prospective (ranks prod) level greaves ∧
    ¬ realized allScales greaves level := by
  refine ⟨tension.2.1,⟨tension.1.1,tension.1.2.1,by unfold ranks; decide⟩,?_⟩
  intro h
  exact absurd (h.1 weakPriority eligible) (by decide)

def doubled (a b : Nat) := two (2*a) (2*b)
def adjusted (w : World) := (w.low + 2) * (w.high + 2)

theorem multiplier (a b : Nat) :
    adjusted (doubled a b) = 4 * prod (two a b) := by
  simp [adjusted,doubled,two,prod,people]
  rw [show 2*a + 2 = 2*(a+1) by omega,show 2*b + 2 = 2*(b+1) by omega]
  rw [Nat.mul_mul_mul_comm]

theorem scale (a b c d : Nat) :
    ranks adjusted (doubled a b) (doubled c d) ↔ ranks prod (two a b) (two c d) := by
  unfold ranks
  rw [multiplier,multiplier]
  omega

theorem units :
    ranks prod (two 1 2) (two 0 6) ∧
    ranks adjusted (doubled 1 2) (doubled 0 6) ∧
    ranks prod (doubled 0 6) (doubled 1 2) ∧
    realized (ranks adjusted) greaves level ∧
    prospective (ranks adjusted) level greaves := by
  refine ⟨?_,?_,?_,?_,tension.1.1,tension.1.2.1,?_⟩ <;>
    simp [realized,ranks,adjusted,greaves,level,doubled,two,sure,rotate,swap,prod,people,mean]

theorem only_increase (f : Nat → Nat) (h : f 72 < f 73) :
    value f (mean level) < value f (mean greaves) := by
  rw [tension.2.2.1,tension.2.2.2]
  simp [value,people,two]
  omega

end Revision

end Philosophy.Arguments.MereAddition
end
