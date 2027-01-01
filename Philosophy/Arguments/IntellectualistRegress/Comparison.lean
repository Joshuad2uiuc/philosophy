module

public import Philosophy.Arguments.IntellectualistRegress.Reconstruction

/-!
# Ryle — The intellectualist regress

When does supplying or accepting a rule warrant its intelligent use, and when must an earlier
performance be postulated?
-/

@[expose] public section
namespace Philosophy.Arguments.IntellectualistRegress

namespace Comparison

open Reconstruction
structure Pupil where
  accepted : Nat → Prop
  recites : Prop
  grasp : Prop
  can : Nat → Prop
  practice : Practice Nat Nat

def able (p : Pupil) := ∃ n, p.can n
def drew (p : Pupil) := ∃ n, p.practice.intelligent n ∧ p.practice.Applied 0 n
def works (p : Pupil) :=
  p.practice.Intellectual ∧ (drew p → p.can 0)
def prior (p : Pupil) := works p ∧ p.practice.Legend
def situated (p : Pupil) := works p ∧ (p.grasp → able p)
def descent (p : Pupil) :=
  ∃ acts : Nat → Nat, Function.Injective acts ∧
    ∀ n, p.practice.Guide (acts (n+1)) (acts n)

def mute (entries ability : Nat → Prop) : Pupil where
  accepted := entries
  recites := True
  grasp := True
  can := ability
  practice := { endless with before := fun _ _ => False, intelligent := fun _ => False, uses := fun _ _ => False }

theorem quiet (entries ability : Nat → Prop) :
    prior (mute entries ability) ∧ ¬drew (mute entries ability) ∧
    ¬descent (mute entries ability) := by
  have h : ¬drew (mute entries ability) := fun ⟨_,a,_⟩ => a
  exact ⟨⟨⟨fun _ f => f.elim, fun a => (h a).elim⟩,fun _ f => f.elim⟩,
     h,fun ⟨_,_,g⟩ => (g 0).1⟩

def conditional (base goal : Prop) : Nat → Prop
  | 0 => base → goal
  | n+1 => (base ∧ conditional base goal n) → goal
theorem valid (base goal : Prop) (h : base → goal) (n : Nat) :
    conditional base goal n := by
  cases n with
  | zero => exact h
  | succ => exact fun p => h p.1

def waiting (entries : Nat → Prop) := mute entries (· = 1)
theorem stop (entries : Nat → Prop) :
    let p := waiting entries
    prior p ∧ works p ∧ situated p ∧ p.recites ∧ p.grasp ∧ able p ∧
    p.accepted = entries ∧ ¬drew p ∧ ¬descent p ∧ ¬p.can 0 := by
  have q := quiet entries (· = 1)
  exact ⟨q.1,q.1.1,⟨q.1.1,fun _ => ⟨1,rfl⟩⟩,trivial,trivial,⟨1,rfl⟩,
    rfl,q.2.1,q.2.2,by simp [waiting,mute]⟩

def infinite : Pupil := ⟨fun _ => True, True, True, fun _ => True, endless⟩

theorem apply_it :
    prior infinite ∧ works infinite ∧ situated infinite ∧ drew infinite ∧
    descent infinite ∧
    (∀ p : Pupil, p.practice.intelligent 0 → p.practice.Applied 0 0 → drew p) := by
  have w : works infinite := ⟨endless_model.1,fun _ => trivial⟩
  exact ⟨⟨w,endless_model.2.2.2.1⟩,w,⟨w,fun _ => ⟨0,trivial⟩⟩,
    ⟨0,trivial,trivial,rfl,rfl⟩,
    ⟨id,fun _ _ h => h,fun n =>
      ⟨trivial,n,⟨trivial,rfl,rfl⟩,Nat.lt_succ_self n,rfl,rfl⟩⟩,fun _ h a => ⟨0,h,a⟩⟩

theorem unable :
    ∃ p, prior p ∧ works p ∧ p.grasp ∧ ¬able p :=
  ⟨mute (fun _ => True) (fun _ => False),(quiet _ _).1,(quiet _ _).1.1,trivial,
    fun ⟨_,h⟩ => h⟩

def unled (p : Pupil) (a : Nat) :=
  p.practice.intelligent a ∧ ¬∃ r, p.practice.Guide r a
def rescue (p : Pupil) :=
  p.practice.intelligent 0 ∧ Acc p.practice.before 0
def chooser (p : Pupil) :=
  p.practice.intelligent 0 ∧ p.practice.Guide 1 0 ∧ unled p 1

theorem regress (p : Pupil) :
    (rescue p → (∃ a, unled p a) ∧ ¬prior p) ∧
    (chooser p → ¬p.practice.Legend ∧ ¬prior p) := by
  constructor
  · rintro ⟨i,a⟩
    obtain ⟨_,x,_,h,j⟩ := p.practice.stopping_point i a
    exact ⟨⟨x,h,j⟩,fun f => p.practice.regress i a f.2⟩
  · intro c
    have h : ¬p.practice.Legend := fun l => c.2.2.2 (l 1 c.2.2.1)
    exact ⟨h,fun f => h f.2⟩

def direct : Pupil := { infinite with
  practice := { endless with
    intelligent := fun n => n ≤ 1
    before := fun x y => x = 1 ∧ y = 0 } }

theorem starts :
    situated direct ∧ works direct ∧ rescue direct ∧ chooser direct ∧ drew direct := by
  have w : works direct :=
    ⟨fun n _ => ⟨n,trivial,rfl,rfl⟩,fun _ => trivial⟩
  have wf : Acc direct.practice.before 0 := by
    refine Acc.intro _ ?_
    rintro x ⟨rfl,_⟩
    exact Acc.intro _ (fun _ h => False.elim (Nat.noConfusion h.2))
  have h : direct.practice.Guide 1 0 :=
    ⟨Nat.le_refl _,0,⟨trivial,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  refine ⟨⟨w,fun _ => ⟨0,trivial⟩⟩,w,⟨Nat.zero_le _,wf⟩,
    ⟨Nat.zero_le _,h,Nat.le_refl _,?_⟩,⟨0,Nat.zero_le _,trivial,rfl,rfl⟩⟩
  rintro ⟨r,k⟩
  exact Nat.noConfusion (direct.practice.earlier k).2

theorem revised (p : Pupil) :
    situated p ↔ works p ∧ ¬(p.grasp ∧ ∀ n, ¬p.can n) := by
  constructor
  · rintro ⟨w,h⟩
    refine ⟨w,?_⟩
    rintro ⟨g,q⟩
    obtain ⟨n,k⟩ := h g
    exact q n k
  · rintro ⟨w,h⟩
    exact ⟨w,fun g => Classical.byContradiction
      (fun n => h ⟨g,fun i k => n ⟨i,k⟩⟩)⟩

theorem capacity (p : Pupil) (h : situated p) (g : p.grasp) : able p := h.2 g

open Classical
noncomputable def wire (p : Pupil) (overrideSignal a b : Bool) :=
  if drew p then overrideSignal else (a && b)
noncomputable def ordinary (p : Pupil) (a b : Bool) := wire p (a && b) a b

theorem hearing (p : Pupil) :
    (∀ a b, ordinary p a b = (a && b)) ∧
    (wire p false true true ≠ wire p true true true ↔ drew p) := by
  by_cases h : drew p <;> simp [wire,ordinary,h]

theorem indistinguishable :
    ∃ p q, situated p ∧ situated q ∧ p.accepted = q.accepted ∧
    (∀ a b, ordinary p a b = ordinary q a b) ∧
    drew p ∧ ¬drew q ∧
    ordinary q true true = true ∧ ordinary q true false ≠ true ∧ ordinary q false true ≠ true := by
  let q := waiting (fun _ => True)
  have k := stop (fun _ => True)
  refine ⟨direct,q,starts.1,k.2.2.1,rfl,fun a b =>
    ((hearing _).1 a b).trans ((hearing _).1 a b).symm,
    starts.2.2.2.2,k.2.2.2.2.2.2.2.1,?_,?_,?_⟩
  · exact (hearing _).1 _ _
  · rw [(hearing _).1]; decide
  · rw [(hearing _).1]; decide

end Comparison

end Philosophy.Arguments.IntellectualistRegress
end
