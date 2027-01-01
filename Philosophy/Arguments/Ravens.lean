module

public import Philosophy.Arguments.Ravens.Readings
public import Philosophy.Arguments.Ravens.Comparison

/-!
# Hempel — The ravens paradox

Apply the likelihood test after conditioning on the background distribution over populations.
-/

@[expose] public section
namespace Philosophy.Arguments.Ravens

namespace Revision
open Comparison
open Comparison.Draw Comparison.Rule Comparison.Item
def V : Pool := ⟨0,0,1,5⟩
def report := single bird
-- Common sampling denominator under p and q. k,j are conditional weights.
def mixture (p q f : Pool) (d : Draw) (r : Item → Prop) (k j : Nat) :=
  mass f d r * ((k+j)*size p d) <
    (k * mass p d r + j * mass q d r) * size f d

theorem old : evidence instanceTest T F any report ∧
    evidence update T F any report ∧ ¬evidence update V F any report := by
  simp [evidence,Comparison.conforming,favors,report,single,pass,mass,size,eligible,T,F,V]

theorem fit : usable T F any report ∧ usable V F any report ∧
    size T any = size V any ∧ V.v = 0 ∧ V.r = 0 ∧ mass V any report = 0 := by
  simp [report,single,mass,size,eligible,usable,T,F,V]

theorem threshold (k j : Nat) : mixture T V F any report k j ↔ j < k := by
  simp [mixture,report,single,mass,size,eligible,T,V,F]
  omega

theorem test : mixture T V F any report 3 1 ∧ ¬mixture T V F any report 1 3 ∧
    ¬mixture T V F any report 1 1 ∧ ¬mixture T V F any report 0 1 :=
  ⟨(threshold ..).mpr (by decide),fun h => (by decide : ¬3<1) ((threshold ..).mp h),
    fun h => Nat.lt_irrefl _ ((threshold ..).mp h),
    fun h => Nat.not_lt_zero _ ((threshold ..).mp h)⟩

theorem old_scope (p q f : Pool) (d : Draw) (r : Item → Prop) :
    mixture p q f d r 1 0 ↔ evidence update p f d r := by
  simp [mixture,evidence,favors]

theorem transfer : (∀ x, report x → Reconstruction.conforms raven black x) ∧
    (∀ x, report x → Reconstruction.conforms (fun y => ¬black y) (fun y => ¬raven y) x) := by
  simp only [report,single,(Comparison.descriptions _).1,(Comparison.descriptions _).2]
  simp [pass]

def adjusted (p q f : Pool) (d : Draw) (r : Item → Prop) (k j : Nat) :=
  mass f d r * ((k+j)*size p d*size q d) <
    (k * mass p d r * size q d + j * mass q d r * size p d) * size f d

theorem common_size (p q f : Pool) (d : Draw) (r : Item → Prop)
    (e : size p d = size q d) (pos : 0 < size q d) (k j : Nat) :
    adjusted p q f d r k j ↔ mixture p q f d r k j := by
  unfold adjusted mixture
  rw [← e] at *
  rw [← Nat.add_mul,← Nat.mul_assoc,Nat.mul_right_comm _ (size p d) (size f d)]
  exact Nat.mul_lt_mul_right pos

def twice (p : Pool) : Pool := ⟨2*p.r,2*p.v,2*p.l,2*p.s⟩
theorem normalization :
    adjusted T (twice V) F any report 2 1 ∧
    ¬adjusted (twice T) V F any report 1 2 ∧
    adjusted T V F any report 3 1 ∧ ¬adjusted T V F any report 1 3 := by
  simp [adjusted,mass,size,eligible,twice,V,F,T,report,single]

noncomputable def trueWeight (k j : Nat) (r : Item → Prop) :=
  k * mass T any r + j * mass V any r
noncomputable def falseWeight (k j : Nat) (r : Item → Prop) :=
  (k+j) * mass F any r

def thenBlack (k j : Nat) :=
  falseWeight k j report * trueWeight k j raven <
    trueWeight k j report * falseWeight k j raven

theorem stages (k j : Nat) :
    trueWeight k j raven = 2*k ∧ falseWeight k j raven = 2*(k+j) ∧
    trueWeight k j report = 2*k ∧ falseWeight k j report = k+j ∧
    (thenBlack k j ↔ 0 < k) := by
  have a : trueWeight k j raven = 2*k := by
    simp [trueWeight,mass,raven,eligible,T,V]; omega
  have b : falseWeight k j raven = 2*(k+j) := by
    simp [falseWeight,mass,raven,eligible,F]; omega
  have c : trueWeight k j report = 2*k := by
    simp [trueWeight,mass,report,single,eligible,T,V]; omega
  have d : falseWeight k j report = k+j := by
    simp [falseWeight,mass,report,single,eligible,F]
  refine ⟨a,b,c,d,?_⟩
  unfold thenBlack
  rw [a,b,c,d,Nat.mul_comm (k+j)]
  cases k with
  | zero => simp
  | succ k =>
    have p := Nat.mul_lt_mul_of_pos_left
      (show k+1+j < 2*(k+1+j) by omega) (show 0 < 2*(k+1) by omega)
    exact iff_of_true p (Nat.zero_lt_succ _)

theorem scarce : thenBlack 1 3 ∧ ¬mixture T V F any report 1 3 ∧
    trueWeight 1 3 raven < falseWeight 1 3 raven ∧
    size V birds = 0 ∧ ¬usable V F birds report := by
  have z : size V birds = 0 := by simp [size,mass,eligible,raven,V]
  refine ⟨(stages ..).2.2.2.2.mpr (by decide),test.2.1,?_,z,?_⟩
  · rw [(stages ..).1,(stages ..).2.1]
    decide
  · intro h
    exact Nat.ne_of_gt h.2.2.1 z

end Revision

end Philosophy.Arguments.Ravens
end
