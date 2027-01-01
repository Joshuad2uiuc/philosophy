module

public import Philosophy.Arguments.UnrealityOfTime.Readings
public import Philosophy.Arguments.UnrealityOfTime.Comparison

/-!
# McTaggart — The unreality of time

Remoteness presupposes temporal comparability. Its variation can be secure even with an
uncertain offset.
-/

@[expose] public section
namespace Philosophy.Arguments.UnrealityOfTime

namespace Revision
open Comparison

structure Archive where
  home : Test
  foreign : Int → Prop
  offsets : Int → Prop
def align (a : Archive) (k : Int) : Test :=
  {a.home with events := fun e => a.home.events e ∨ a.foreign (e-k)}
def anchored (a : Archive) (e d : Int) :=
  a.foreign e ∧ (∃ k, a.offsets k) ∧ ∀ k, a.offsets k → d = e+k
def index (a : Archive) : Test :=
  {a.home with events := fun d => a.home.events d ∨ ∃ e, anchored a e d}
def witness (a : Archive) := broader (index a)
def record (away : Bool) : Archive :=
  ⟨⟨0,1,0,0,fun e => away = false ∧ e = -1⟩,
    fun e => away = true ∧ e = -1,fun _ => False⟩
theorem literal (b : Bool) :
    ¬ordinary (align (record b) 0) ∧ broader (align (record b) 0) := by
  refine ⟨fun n => n rfl,.inr ⟨-1,?_,by change (0:Int)-(-1) ≠ 1-(-1); decide⟩⟩
  cases b
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩
theorem varies (a : Archive) :
    witness a ↔ ordinary a.home ∨
     ((∃ e, a.home.events e) ∨ (∃ e, a.foreign e) ∧ ∃ k, a.offsets k ∧
      ∀ j, a.offsets j → j = k) ∧ a.home.start ≠ a.home.finish := by
  unfold witness broader
  rw [exact_cost]
  simp only [index,ordinary,anchored]
  have h : (∃ d, a.home.events d ∨ ∃ e, a.foreign e ∧ (∃ k, a.offsets k) ∧
      ∀ k, a.offsets k → d = e + k) ↔
      (∃ e, a.home.events e) ∨ (∃ e, a.foreign e) ∧ ∃ k, a.offsets k ∧
      ∀ j, a.offsets j → j = k := by
    constructor
    · rintro ⟨d,g|⟨e,r,⟨k,u⟩,p⟩⟩
      · exact .inl ⟨d,g⟩
      exact .inr ⟨⟨e,r⟩,k,u,fun j v => by have := p k u; have := p j v; omega⟩
    rintro (⟨d,g⟩|⟨⟨e,r⟩,k,u,p⟩)
    · exact ⟨d,.inl g⟩
    exact ⟨e+k,.inr ⟨e,r,⟨k,u⟩,fun j v => by rw [p j v]⟩⟩
  rw [h]

theorem distinction (b : Bool) : witness (record b) ↔ b = false := by
  rw [varies]
  simp [record,ordinary]
theorem offset (k : Int) :
    distance (align (record true) k) ∧
    ((1:Int)-(-1+k)) - (0-(-1+k)) = 1 := by
  rw [exact_cost]
  exact ⟨⟨⟨-1+k,.inr ⟨rfl,by omega⟩⟩,by change (0:Int) ≠ 1; decide⟩,by omega⟩
theorem earlier (x : Test) :
    witness ⟨x,fun _ => False,fun _ => False⟩ ↔ broader x := by
  rw [varies]
  simp [broader,exact_cost]

def robust (a : Archive) :=
  ordinary a.home ∨ distance a.home ∨
    ((∃ k, a.offsets k) ∧ ∀ k, a.offsets k → distance (align a k))
theorem weaker (a : Archive) (h : witness a) : robust a := by
  rw [varies] at h
  rcases h with e|⟨h,t⟩
  · exact .inl e
  rcases h with x|⟨⟨e,i⟩,k,j,_⟩
  · exact .inr (.inl ((exact_cost _).mpr ⟨x,t⟩))
  exact .inr (.inr ⟨⟨k,j⟩,fun d _ => (exact_cost _).mpr
    ⟨⟨e+d,.inr (by simpa using i)⟩,t⟩⟩)
def uncertain := {record true with offsets := fun k => k=0 ∨ k = -2}
theorem robust_test (b : Bool) :
    (robust (record b) ↔ b = false) ∧ robust uncertain ∧ ¬witness uncertain := by
  refine ⟨?_,.inr (.inr ⟨⟨0,.inl rfl⟩,fun k _ => offset k |>.1⟩),?_⟩
  · simp [robust,ordinary,exact_cost,record]
  rw [varies]
  simp [ordinary,uncertain,record]

theorem anchored_past (k : Int) (h : uncertain.offsets k) :
    -1+k < uncertain.home.start ∧ -1+k < uncertain.home.finish ∧
    witness {uncertain with offsets := fun j => j=k} := by
  change k=0 ∨ k = -2 at h
  rw [varies]
  simp [uncertain,record]
  omega
theorem prior (x : Test) :
    robust ⟨x,fun _ => False,fun _ => False⟩ ↔ broader x := by
  simp [robust,broader]

end Revision

end Philosophy.Arguments.UnrealityOfTime
end
