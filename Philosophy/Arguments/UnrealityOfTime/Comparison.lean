module

public import Philosophy.Arguments.UnrealityOfTime.Reconstruction

/-!
# McTaggart — The unreality of time

Ordinary stationarity leaves room for the very change McTaggart invokes.
-/

@[expose] public section
namespace Philosophy.Arguments.UnrealityOfTime

namespace Comparison
open Reconstruction Reconstruction.Tense

-- Years start at 1. The alternative schedule resets after 59 years.
structure Ice where
  west : Prop
  east : Prop
  south : Prop
def pattern (y : Nat) : Ice := ⟨y%3 = 0,y%4 = 0,y%5 = 0⟩
def simultaneous (x : Ice) := x.west ∧ x.east ∧ x.south
def shortYear (n : Nat) := n%59+1
def longYear (n : Nat) := 60*(n/59)+shortYear n
def shortLaw (y : Nat) := pattern (shortYear (y-1))

theorem cycle (y : Nat) : simultaneous (pattern y) ↔ y%60 = 0 := by
  simp only [simultaneous,pattern]
  omega

theorem skip (y : Nat) : ¬ simultaneous (shortLaw y) := by
  unfold shortLaw
  rw [cycle]
  unfold shortYear
  omega

theorem visible (n : Nat) :
    pattern (longYear n) = shortLaw (n+1) ∧ ¬ simultaneous (pattern (longYear n)) := by
  have h : pattern (longYear n) = shortLaw (n+1) := by
    simp [longYear,shortLaw,pattern,shortYear]
    <;> omega
  exact ⟨h,by rw [h]; exact skip _⟩

theorem covers (y : Nat) (pos : 0 < y) :
    (∃ n, longYear n = y) ↔ ¬ simultaneous (pattern y) := by
  constructor
  · rintro ⟨n,rfl⟩
    exact (visible n).2
  rw [cycle]
  intro h
  refine ⟨59*(y/60)+(y%60-1),?_⟩
  unfold longYear shortYear
  omega

theorem evidence :
    (∀ n, pattern (longYear n) = shortLaw (n+1)) ∧ simultaneous (pattern 60) ∧
    (∀ y, ¬ simultaneous (shortLaw y)) :=
  ⟨fun n => (visible n).1,(cycle _).mpr rfl,skip⟩

theorem order (i j : Nat) (h : i < j) : longYear i < longYear j := by
  unfold longYear shortYear
  omega

-- All ordinary features under discussion are unchanged if the two
-- states are identical. Dates are separate inputs, never color samples.
structure Test where
  start : Int
  finish : Int
  oldState : Nat
  newState : Nat
  events : Int → Prop

def ordinary (x : Test) := x.oldState ≠ x.newState
def labels (x : Test) := ∃ e, x.events e ∧ series e x.start ≠ series e x.finish
abbrev Rule := Test → Prop

theorem projection (x : Test) :
    labels x ↔ changes (fun e : {i // x.events i} =>
      fun b : Bool => series e.val (if b then x.start else x.finish)) := by
  constructor
  · rintro ⟨e,h,d⟩
    exact ⟨⟨e,h⟩,true,false,d⟩
  rintro ⟨e,t,u,h⟩
  refine ⟨e.val,e.property,?_⟩
  cases t <;> cases u <;> simp_all <;> grind

def fixed := ∀ e f t u : Int, e < f → t < u → f < e
def passing (r : Rule) :=
  ∀ x, ¬ ordinary x → (∃ e, x.events e ∧ series e x.start = future ∧
    series e x.finish = present) → r x
def receding (x : Test) :=
  ¬ ordinary x ∧ x.start < x.finish ∧ ∃ e, e < x.start ∧ ∀ j, x.events j ↔ j = e
def anne (r : Rule) := ∀ x, receding x → x.finish = x.start+1 → r x
def color (r : Rule) := ∀ x, x.oldState = 0 → x.newState = 1 → r x
def dated (s : Nat) (t : Int) := s = 0 ∧ t < 1
def grue := ∀ x, x.oldState = 0 → x.newState = 0 →
  dated x.oldState x.start → ¬ dated x.newState x.finish → ordinary x
def regional (a : Ice) := (¬ a.west ∨ ¬ a.east ∨ ¬ a.south)
def overlap (r : Rule) := ∀ x, receding x → ∀ a, ¬ regional a → r x
def silent := ∀ (clock : Int → Nat) (t u : Int), (∀ v, t ≤ v → v ≤ u → clock v = clock t) → t = u

-- An observation stream must visit every positive, non-silent year in order.
def fits (law : Nat → Ice) := ∃ readout : Nat → Nat,
  (∀ i, 0 < readout i) ∧ (∀ i j, i < j → readout i < readout j) ∧
  (∀ y, 0 < y → ((∃ i, readout i = y) ↔ ¬ simultaneous (law y))) ∧
  ∀ i, law (readout i) = pattern (longYear i)
def skipped := ∀ law, fits law → ∃ y, 0 < y ∧ simultaneous (law y)

theorem compatible : fits pattern ∧ fits shortLaw ∧ ¬ skipped := by
  have f : fits shortLaw := by
    refine ⟨fun i => i+1,by simp,fun i j h => Nat.succ_lt_succ h,?_,fun i => (visible i).1.symm⟩
    intro y h
    exact ⟨fun _ => skip y,fun _ => ⟨y-1,by dsimp; omega⟩⟩
  refine ⟨⟨longYear,?_,order,covers,fun _ => rfl⟩,f,?_⟩
  · intro i
    unfold longYear shortYear
    omega
  intro h
  obtain ⟨y,_,k⟩ := h _ f
  exact skip y k

def pastOnly : Test := ⟨1,2,0,0,fun e => e = 0⟩
def arrival : Test := ⟨0,1,0,0,fun e => e = 1⟩
def paint : Test := ⟨0,1,0,1,fun _ => False⟩

theorem witnesses :
    receding pastOnly ∧ ¬ labels pastOnly ∧ ¬ ordinary pastOnly ∧
    ¬ ordinary arrival ∧ labels arrival ∧ ordinary paint ∧ ¬ labels paint ∧
    ¬ regional (pattern 60) := by
  simp [receding,ordinary,labels,pastOnly,arrival,paint,series,regional,pattern]
  exact ⟨0,by decide,fun _ => Iff.rfl⟩

theorem controls : ¬ fixed ∧ ¬ grue ∧ ¬ silent ∧ ¬ skipped := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,compatible.2.2⟩
  · have := h 0 1 0 1 (by decide) (by decide)
    omega
  · exact witnesses.2.2.2.1 (h arrival rfl rfl (by simp [dated,arrival]) (by simp [dated,arrival]))
  exact (by decide : (0:Int) ≠ 1) (h (fun _ => 0) 0 1 (by simp))

theorem first :
    ¬ fixed ∧ passing labels ∧ ¬ anne labels ∧ ¬ color labels ∧
    ¬ grue ∧ ¬ overlap labels ∧ ¬ silent ∧ ¬ skipped := by
  obtain ⟨a,b,c,d⟩ := controls
  obtain ⟨p,q,_,_,_,_,f,g⟩ := witnesses
  refine ⟨a,?_,fun h => q (h pastOnly p rfl),fun h => f (h paint rfl rfl),
    b,fun h => q (h pastOnly p _ g),c,d⟩
  rintro x _ ⟨e,mem,i,j⟩
  exact ⟨e,mem,by rw [i,j]; simp⟩

theorem second :
    ¬ fixed ∧ ¬ passing ordinary ∧ ¬ anne ordinary ∧ color ordinary ∧
    ¬ grue ∧ ¬ overlap ordinary ∧ ¬ silent ∧ ¬ skipped := by
  obtain ⟨a,b,c,d⟩ := controls
  obtain ⟨p,_,q,t,_,_,_,g⟩ := witnesses
  refine ⟨a,fun h => t (h arrival t ⟨1,rfl,by decide,by decide⟩),
    fun h => q (h pastOnly p rfl),?_,b,fun h => q (h pastOnly p _ g),c,d⟩
  intro x e f
  simp [ordinary,e,f]

def distance (x : Test) := ∃ e, x.events e ∧ x.start-e ≠ x.finish-e
def broader (x : Test) := ordinary x ∨ distance x

theorem exact_cost (x : Test) :
    distance x ↔ (∃ e, x.events e) ∧ x.start ≠ x.finish := by
  constructor
  · rintro ⟨e,h,ne⟩
    exact ⟨⟨e,h⟩,by omega⟩
  rintro ⟨⟨e,h⟩,ne⟩
  exact ⟨e,h,by omega⟩

theorem past_move (x : Test) (h : receding x) : distance x ∧ ¬ labels x := by
  obtain ⟨_,lt,e,early,unique⟩ := h
  refine ⟨(exact_cost x).mpr ⟨⟨e,(unique e).mpr rfl⟩,by omega⟩,?_⟩
  rintro ⟨i,mem,ne⟩
  have := (unique i).mp mem
  exact ne (by simp [series,show i < x.start by omega,show i < x.finish by omega])

theorem third :
    ¬ fixed ∧ passing broader ∧ anne broader ∧ color broader ∧
    ¬ grue ∧ overlap broader ∧ ¬ silent ∧ ¬ skipped := by
  obtain ⟨a,b,c,d⟩ := controls
  refine ⟨a,?_,fun x recd _ => .inr (past_move x recd).1,?_,b,
    fun x recd _ _ => .inr (past_move x recd).1,c,d⟩
  · rintro x _ ⟨e,mem,y,z⟩
    exact .inr ((exact_cost x).mpr ⟨⟨e,mem⟩,fun h => by rw [h,z] at y; cases y⟩)
  intro x g u
  exact .inl (second.2.2.2.1 x g u)

def interval (y : Nat) : Test := ⟨y,y+1,0,0,fun e => e = 0⟩
theorem during :
    simultaneous (pattern 60) ∧ receding (interval 60) ∧
    ¬ labels (interval 60) ∧ ¬ ordinary (interval 60) ∧ broader (interval 60) := by
  have h : receding (interval 60) :=
    ⟨by simp [ordinary,interval],by decide,0,by decide,fun _ => Iff.rfl⟩
  exact ⟨evidence.2.1,h,(past_move _ h).2,h.1,.inr (past_move _ h).1⟩

theorem archive (n : Nat) (e : Int) (old : e ≤ 0) :
    series e (longYear n) = past ∧ series e ((n+1 : Nat) : Int) = past ∧
    (((longYear n : Int) - e = ((n+1 : Nat) : Int) - e) ↔ n < 59) ∧
    (longYear n : Int) - e - (((n+1 : Nat) : Int) - e) = (n/59 : Nat) := by
  have pos : 0 < longYear n := by unfold longYear shortYear; omega
  have low : e < longYear n := by omega
  have hi : e < ((n+1 : Nat) : Int) := by omega
  simp only [series,ite_eq_left low,ite_eq_left hi]
  have h : longYear n = n + 1 + n/59 := by unfold longYear shortYear; omega
  refine ⟨trivial,trivial,?_⟩
  omega

theorem precise (e : Int) (old : e ≤ 0) :
    (longYear 58 : Int)-e = 59-e ∧ (longYear 59 : Int)-e ≠ 60-e ∧
    pattern (longYear 59) = shortLaw 60 ∧
    series e (longYear 59) = series e 60 := by
  have h := archive 59 e old
  refine ⟨(archive 58 e old).2.2.1.mpr (by decide),?_,evidence.1 59,h.1.trans h.2.1.symm⟩
  exact fun eq => (by decide : ¬ 59 < (59:Nat)) (h.2.2.1.mp eq)
theorem sparse :
    ∃ x, x.start < x.finish ∧ ¬ broader x ∧
    ∃ y, y.start = x.start ∧ y.finish = x.finish ∧ ¬ ordinary y ∧ labels y := by
  exact ⟨⟨0,1,0,0,fun _ => False⟩,by decide,by simp [broader,ordinary,distance],
    arrival,rfl,rfl,witnesses.2.2.2.1,witnesses.2.2.2.2.1⟩
end Comparison

end Philosophy.Arguments.UnrealityOfTime
end
