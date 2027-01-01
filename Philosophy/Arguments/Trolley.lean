module

public import Philosophy.Arguments.Trolley.Readings
public import Philosophy.Arguments.Trolley.Comparison

/-!
# Foot and Thomson — The trolley problem

Use the route as a constraint and distinguish killing by default from the option of abstaining.
-/

@[expose] public section
namespace Philosophy.Arguments.Trolley

namespace Revision
open Comparison

open Reconstruction
structure Choice where
  how : Stages
  size : Nat
  kills : Bool
  willing : Bool
abbrev driver : Choice := ⟨simple spur,5,true,false⟩
abbrev watcher : Choice := ⟨simple spur,5,false,false⟩
def better (p : Choice) :=
  toll p.size (clear p.how.plan.2 true true false) <
    toll p.size (clear p.how.plan.2 false true false)
def shifts (p : Choice) := p.kills = false ∧ p.willing = false
def demands (p : Choice) := p.kills = true ∧ better p ∧ assessed p.how
abbrev Policy := Bool → Prop
def fits (p : Choice) (v : Policy) :=
  (∃ i, v i) ∧ (v true → assessed p.how ∧ ¬shifts p) ∧
  (demands p → ¬v false)
def grants (p : Choice) := ∀ v, fits p v → v true
def bars (p : Choice) := ∀ v, fits p v → ¬v true
def only (a : Bool) : Policy := fun i => i = a

theorem inherited :
    redirect driver.how.plan ∧ redirect watcher.how.plan ∧
    assessed driver.how ∧ assessed watcher.how :=
  ⟨first.1,first.1,fourth.1,fourth.1⟩

theorem sound (p : Choice) :
    fits p (only true) ↔ assessed p.how ∧ ¬shifts p :=
  ⟨fun h => h.2.1 rfl,fun h => ⟨⟨_,rfl⟩,fun _ => h,fun _ => Bool.false_ne_true⟩⟩
theorem decline (p : Choice) :
    fits p (only false) ↔ ¬demands p :=
  ⟨fun h k => h.2.2 k rfl,fun h =>
    ⟨⟨_,rfl⟩,fun k => (Bool.false_ne_true k.symm).elim,fun k => (h k).elim⟩⟩
theorem live (p : Choice) : ∃ v, fits p v := by
  by_cases h : demands p
  · exact ⟨_,(sound p).mpr ⟨h.2.2,fun b => Bool.false_ne_true (b.1.symm.trans h.1)⟩⟩
  exact ⟨_,(decline p).mpr h⟩
theorem required (p : Choice) : grants p ↔ demands p := by
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun k => Bool.false_ne_true (h _ ((decline p).mpr k)).symm
  intro d v h
  obtain ⟨i,l⟩ := h.1
  cases i
  · exact (h.2.2 d l).elim
  exact l

theorem avoid (p : Choice) : bars p ↔ ¬(assessed p.how ∧ ¬shifts p) :=
  ⟨fun h k => h _ ((sound p).mpr k) rfl,fun h _ k t => h (k.2.1 t)⟩

theorem burden (s : Stages) (n : Nat) (a : Bool) :
    grants ⟨s,n,true,a⟩ ↔ assessed s ∧ 1 < n := by
  rw [required]
  refine ⟨fun h => ⟨h.2.2,(reduce n s.plan.2 h.2.2.1.2.1).mp h.2.1⟩,
    fun h => ⟨rfl,(reduce n s.plan.2 h.1.1.2.1).mpr h.2,h.1⟩⟩

theorem cases : grants driver ∧ bars watcher ∧ ¬grants watcher ∧
    fits driver (only true) ∧ fits watcher (only false) :=
  ⟨(burden ..).mpr ⟨fourth.1,by decide⟩,
   (avoid _).mpr (fun h => h.2 ⟨rfl,rfl⟩),
   fun h => Bool.false_ne_true ((required _).mp h).1,
   (sound _).mpr ⟨fourth.1,fun h => Bool.false_ne_true h.1.symm⟩,
   (decline _).mpr (fun h => Bool.false_ne_true h.1)⟩

theorem priority_case (n : Nat) (d w : Bool) :
    grants ⟨simple spur,n,d,w⟩ ↔ priority n d siding := by
  rw [required,priority_iff,advantage_iff]
  have e : Effective siding := rfl
  have z : better ⟨simple spur,n,d,w⟩ ↔ 1 < n := reduce n [] rfl
  simp only [demands,z,e,fourth.1,true_and,and_true]

def rights (p : Choice) (known : Bool) (v : Policy) :=
  fits p v ∧ (p.kills = false → known = true → ¬v true)
def updated (p : Choice) (known : Bool) := ∀ v, rights p known v → v true
def refused (p : Choice) (known : Bool) := ∀ v, rights p known v → ¬v true
abbrev willing := {watcher with willing := true}
theorem right_limit (p : Choice) (k : Bool) :
    updated p k ↔ grants p := by
  refine ⟨fun h => (required p).mpr ?_,fun h v t => h v t.1⟩
  apply Classical.byContradiction
  intro z
  have f := h (only false) ⟨(decline p).mpr z,fun _ _ => Ne.symm Bool.false_ne_true⟩
  exact Bool.false_ne_true f.symm
theorem retest (k : Bool) :
    updated driver k ∧ refused watcher k ∧ ¬updated watcher k ∧
    rights driver k (only true) ∧ rights watcher k (only false) :=
  ⟨(right_limit _ _).mpr cases.1,fun v h => cases.2.1 v h.1,
    fun h => cases.2.2.1 ((right_limit _ _).mp h),
    ⟨cases.2.2.2.1,fun h => (Bool.false_ne_true h.symm).elim⟩,
    ⟨cases.2.2.2.2,fun _ _ => Ne.symm Bool.false_ne_true⟩⟩

theorem extra :
    rights willing false (only true) ∧ rights willing false (only false) ∧
    rights willing true (only false) ∧ refused willing true ∧
    ¬updated willing false ∧ ¬refused willing false := by
  have yes : rights willing false (only true) :=
    ⟨(sound _).mpr ⟨fourth.1,fun h => Bool.false_ne_true h.2.symm⟩,
     fun _ k => (Bool.false_ne_true k).elim⟩
  have no (k : Bool) : rights willing k (only false) :=
    ⟨(decline _).mpr (fun h => Bool.false_ne_true h.1),fun _ _ => Ne.symm Bool.false_ne_true⟩
  exact ⟨yes,no false,no true,fun _ h => h.2 rfl rfl,
    fun h => Bool.false_ne_true (h _ (no false)).symm,fun h => h _ yes rfl⟩
theorem return_panel (w k : Bool) (c : Case) :
    updated ⟨simple c,5,true,w⟩ k ↔ assessed (simple c) := by
  rw [right_limit,burden]
  simp

theorem watcher_limit (c : Case) (k : Bool) :
    refused ⟨simple c,5,false,false⟩ k :=
  fun _ h t => (h.1.2.1 t).2 ⟨rfl,rfl⟩

theorem controls :
    (∃ v : Policy, (∃ i, v i) ∧ (v true → assessed driver.how ∧ ¬shifts driver)
       ∧ ¬v true) ∧
    (∃ v : Policy, (∃ i, v i) ∧ (v true → assessed watcher.how) ∧
       (demands watcher → ¬v false) ∧ v true) ∧
    demands ⟨completeTurn,5,true,false⟩ ∧ ¬demands ⟨accelerate,5,true,false⟩ := by
  refine ⟨⟨only false,⟨false,rfl⟩,fun k => (Bool.false_ne_true k.symm).elim,
    Ne.symm Bool.false_ne_true⟩,⟨only true,⟨true,rfl⟩,fun _ => fourth.1,
    fun _ => Bool.false_ne_true,rfl⟩,?_,fun h => split.2.2.2.1 h.2.2⟩
  exact (required _).mp ((burden ..).mpr ⟨split.2.2.2.2,by decide⟩)

end Revision

end Philosophy.Arguments.Trolley
end
