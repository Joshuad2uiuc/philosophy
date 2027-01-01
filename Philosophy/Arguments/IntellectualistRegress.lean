module

public import Philosophy.Arguments.IntellectualistRegress.Readings
public import Philosophy.Arguments.IntellectualistRegress.Comparison

/-!
# Ryle — The intellectualist regress

Distinguish the conditions under which a technique is retained from the conditions under which
an agent can presently use it.
-/

@[expose] public section
namespace Philosophy.Arguments.IntellectualistRegress

namespace Revision
open Comparison
abbrev Window := Nat → Prop
def possible (p : Pupil) (w : Window) := ∃ n, w n ∧ p.can n
def bounded (w : Window) (p : Pupil) := works p ∧ (p.grasp → possible p w)
def entails (r : Pupil → Prop) (w : Window) :=
  ∀ p, r p → p.grasp → possible p w
def allDays : Window := fun _ => True
def tour : Window := fun n => 0 < n

theorem criterion (u v : Window) :
    entails (bounded u) v ↔ ∀ n, u n → v n := by
  constructor
  · intro h n a
    let p := mute (fun _ => True) (· = n)
    have ok : bounded u p := ⟨(Comparison.quiet _ _).1.1,fun _ => ⟨n,a,rfl⟩⟩
    obtain ⟨i,b,e⟩ := h p ok trivial
    have k : i = n := e
    exact k ▸ b
  · intro h p m g
    obtain ⟨n,a,t⟩ := m.2 g
    exact ⟨n,h n a,t⟩

theorem direct_test : ¬entails works tour := by
  obtain ⟨p,_,w,g,n⟩ := Comparison.unable
  intro h
  obtain ⟨i,_,a⟩ := h p w g
  exact n ⟨i,a⟩

theorem locked : entails (bounded tour) tour :=
  (criterion _ _).mpr fun _ => id

theorem retained : ¬entails (bounded allDays) tour :=
  fun h => Nat.lt_irrefl 0 ((criterion _ _).mp h 0 trivial)

theorem unbounded (p : Pupil) : bounded allDays p ↔ situated p := by
  simp [bounded,possible,allDays,situated,able]

def trained (w : Window) (p : Pupil) := bounded w p ∧ p.grasp
def piano (n : Nat) := mute (fun _ => True) (· = n)

theorem examples : trained tour (piano 1) ∧ ¬drew (piano 1) ∧
    trained allDays (piano 0) ∧ ¬possible (piano 0) tour ∧ ¬drew (piano 0) := by
  refine ⟨⟨⟨(Comparison.quiet _ _).1.1,fun _ => ⟨1,Nat.zero_lt_one,rfl⟩⟩,trivial⟩,
    (Comparison.quiet _ _).2.1,⟨⟨(Comparison.quiet _ _).1.1,
      fun _ => ⟨0,trivial,rfl⟩⟩,trivial⟩,?_,(Comparison.quiet _ _).2.1⟩
  rintro ⟨n,h,e⟩
  exact (Nat.ne_of_gt h) e

theorem guide : bounded allDays direct ∧ rescue direct ∧ chooser direct ∧ ¬prior direct :=
  ⟨(unbounded _).mpr Comparison.starts.1,Comparison.starts.2.2.1,
   Comparison.starts.2.2.2.1,((Comparison.regress _).1 Comparison.starts.2.2.1).2⟩

def windowed (p : Pupil) (w : Window) : Pupil :=
  { p with can := fun n => w n ∧ p.can n }

theorem adoption (p : Pupil) (w : Window) :
    situated (windowed p w) ↔ bounded w p ∧ (drew p → w 0) := by
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨⟨⟨a,fun k => (b k).2⟩,c⟩,fun k => (b k).1⟩
  · rintro ⟨⟨⟨a,b⟩,c⟩,e⟩
    exact ⟨⟨a,fun k => ⟨e k,b k⟩⟩,c⟩

theorem all_tour : entails (fun p => situated (windowed p tour)) tour ∧
    situated (windowed (piano 1) tour) ∧ ¬situated (windowed (piano 0) tour) := by
  have e : entails (fun p => situated (windowed p tour)) tour :=
    fun p k g => Comparison.capacity _ k g
  exact ⟨e,(adoption _ _).mpr ⟨examples.1.1,fun k => (examples.2.1 k).elim⟩,
    fun h => examples.2.2.2.1 (e _ h trivial)⟩

def skill (p : Bool → Pupil) (w : Window) := ∃ m, (p m).grasp ∧ possible (p m) w
def former (b : Bool) : Pupil :=
  if b then { piano 1 with grasp := False } else piano 0

theorem heard : trained allDays (former false) ∧ (former true).recites ∧
    possible (former true) tour ∧ ¬skill former tour ∧
    skill (fun b => if b then piano 1 else piano 0) tour := by
  refine ⟨examples.2.2.1,trivial,⟨1,Nat.zero_lt_one,rfl⟩,?_,
    ⟨true,trivial,⟨1,Nat.zero_lt_one,rfl⟩⟩⟩
  rintro ⟨b,g,k⟩
  cases b
  · exact examples.2.2.2.1 k
  · exact g

-- Practical capacity requires a learned method and bodily access at the same time.
def play (trainedHere : Bool) (feasible : Window) : Pupil :=
  { piano 1 with grasp := trainedHere = true, can := fun n => trainedHere = true ∧ feasible n }
def repertoire (learned : Bool) (alternative : Window) (b : Bool) :=
  if b then play learned alternative else play true (· = 0)

theorem teaching (l : Bool) (w : Window) :
    skill (repertoire l w) tour ↔ l = true ∧ ∃ n, tour n ∧ w n := by
  constructor
  · rintro ⟨b,g,n,t,k⟩
    cases b
    · exact False.elim ((Nat.ne_of_gt t) (show True ∧ n = 0 from ⟨trivial,k.2⟩).2)
    · exact ⟨g,n,t,k.2⟩
  · rintro ⟨h,n,t,k⟩
    exact ⟨true,h,n,t,h,k⟩

theorem second_method :
    ¬possible (play false tour) tour ∧
    ¬skill (repertoire false tour) tour ∧
    ¬skill (repertoire true (· = 0)) tour ∧
    skill (repertoire true tour) tour ∧ trained allDays (play true (· = 0)) := by
  refine ⟨?_,?_,?_,(teaching _ _).mpr ⟨rfl,1,Nat.zero_lt_one,Nat.zero_lt_one⟩,?_⟩
  · rintro ⟨n,t,k⟩
    exact Bool.false_ne_true k.1
  · exact fun h => Bool.false_ne_true ((teaching _ _).mp h).1
  · intro h
    obtain ⟨n,t,k⟩ := ((teaching _ _).mp h).2
    exact Nat.ne_of_gt t k
  · have a : works (play true (· = 0)) :=
      (Comparison.quiet (fun _ => True) (fun n => true = true ∧ n = 0)).1.1
    exact ⟨⟨a,fun _ => ⟨0,trivial,rfl,rfl⟩⟩,rfl⟩

end Revision

end Philosophy.Arguments.IntellectualistRegress
end
