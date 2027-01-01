module

public import Philosophy.Arguments.IsOught.Reconstruction

/-!
# Hume — The is–ought gap

Which judgments about an agent’s duty follow from settled facts and an explicitly indicated
standard?
-/

@[expose] public section
namespace Philosophy.Arguments.IsOught

namespace Comparison

open Reconstruction.DML Reconstruction.DML.Ability
inductive Reading | fact | guarantee | deliberative
open Reading
variable {W C : Type}
def secures (c : W → C) (q : W → Prop) (w : W) :=
  ∀ v, c v = c w → q v
def sees (r : Reading) (c : W → C) (q : W → Prop) (w : W) :=
  match r with
  | fact => q w
  | guarantee => secures c q w
  | deliberative => secures c q w ∧ ∃ v, ¬q v
def duty (r : Reading) (s : Standard W) (c : W → C) (q : W → Prop) :=
  Ought s (sees r c q)
def refrain (r : Reading) (s : Standard W) (c : W → C) (q : W → Prop) :=
  duty r s c (fun w => ¬sees r c q w)

theorem realizes (r : Reading) (c : W → C) (q : W → Prop) (w : W) :
    sees r c q w → q w := by
  cases r
  · exact id
  · exact fun h => h w rfl
  exact fun h => h.1 w rfl
theorem denial (r : Reading) (s : Standard W) (c : W → C) (q : W → Prop) (h : ∀ w, ¬q w) :
    ¬duty r s c q := by
  obtain ⟨w,i⟩ := s.inhabited
  exact fun d => h w (realizes r c q w (d w i))
theorem opposite (r : Reading) (s : Standard W) (c : W → C) (q : W → Prop) (h : ∀ w, ¬q w) :
    duty r s c (fun w => ¬q w) ↔ r ≠ deliberative := by
  cases r
  · exact ⟨fun _ => by grind,fun _ w _ => h w⟩
  · exact ⟨fun _ => by grind,fun _ _ _ v _ => h v⟩
  obtain ⟨w,i⟩ := s.inhabited
  refine ⟨fun d _ => ?_,fun e => False.elim (e rfl)⟩
  obtain ⟨v,no⟩ := (d w i).2
  exact no (h v)
theorem inevitable (r : Reading) (s : Standard W) (c : W → C) (q : W → Prop) (h : ∀ w, ¬q w) :
    refrain r s c q ↔ r ≠ deliberative :=
  opposite r s c (sees r c q) (fun w k => h w (realizes r c q w k))

def risky (s : Bool × Bool) := s.1 ∧ s.2
def best := only (true,true)
def dance (s : Bool × Bool) := s.1 ∨ s.2
def party := only (true,false)
theorem risk (r : Reading) :
    (¬ duty r best Prod.fst risky ↔ r ≠ fact) ∧
    (refrain r best Prod.fst risky ↔ r = guarantee) := by
  cases r <;> simp [refrain,duty,Ought,only,best,sees,secures,risky,
    Bool.forall_bool,Bool.exists_bool]
theorem partners (r : Reading) :
    duty r party Prod.fst dance ∧
    (duty r party Prod.snd dance ↔ r = fact) ∧
    (refrain r party Prod.snd dance ↔ r ≠ fact) ∧
    ¬duty r party Prod.snd (fun w => ¬dance w) := by
  cases r <;> simp [refrain,duty,Ought,only,party,sees,secures,dance,
    Bool.forall_bool,Bool.exists_bool]

theorem fixed_choice (c : W → C) (q : W → Prop) {w v : W} (same : c v = c w) :
    secures c q w ↔ secures c q v :=
  ⟨fun h u e => h u (e.trans same),fun h u e => h u (e.trans same.symm)⟩

theorem choice_test (s : Standard W) (c : W → C) (q : W → Prop) :
    refrain guarantee s c q ↔ ∀ w, s.S w → ¬secures c q w :=
  ⟨fun d w i => d w i w rfl,
    fun h w i _ e k => h w i ((fixed_choice c q e).mpr k)⟩
theorem alternate (s : Standard W) (c : W → C) (q : W → Prop) :
    refrain deliberative s c q ↔ refrain guarantee s c q ∧ ∃ v, secures c q v := by
  rw [choice_test]
  obtain ⟨w,i⟩ := s.inhabited
  constructor
  · intro h
    obtain ⟨v,u⟩ := (h w i).2
    have a : sees deliberative c q v := Classical.byContradiction u
    exact ⟨fun z j k => (h z j).1 z rfl ⟨k,a.2⟩,v,a.1⟩
  rintro ⟨h,v,u⟩
  have e : ∃ y, ¬q y := by
    apply Classical.byContradiction
    exact fun no => h w i (fun y _ => Classical.byContradiction (fun ny => no ⟨y,ny⟩))
  exact fun z j => ⟨fun y k a => h z j ((fixed_choice c q k).mpr a.1),v,fun f => f ⟨u,e⟩⟩

theorem monotone (c : W → C) (s : Standard W) {p q : W → Prop} (inc : ∀ w, p w → q w) :
    duty guarantee s c p → duty guarantee s c q :=
  fun d w i v k => inc v (d w i v k)
theorem loss :
    duty deliberative party Prod.fst dance ∧
    ¬duty deliberative party Prod.fst (fun _ => True) := by
  refine ⟨(partners _).1,fun d => ?_⟩
  obtain ⟨_,n⟩ := (d _ rfl).2
  exact n True.intro
theorem settled_example (r : Reading) :
    ∃ q : Bool → Prop, (∀ w, ¬q w) ∧ ¬duty r (only false) id q :=
  ⟨fun _ => False,fun _ => id,denial r _ _ _ (fun _ => id)⟩

theorem ability_bridge (s : Standard W) (c : W → C) :
    (∀ q, Ought s q → ∃ w, secures c q w) ↔ ∃ w, secures c s.S w := by
  constructor
  · exact fun h => h s.S (fun _ i => i)
  rintro ⟨w,h⟩ q d
  exact ⟨w,fun v k => d v (h v k)⟩
theorem duty_bridge (s : Standard W) (c : W → C) :
    (∀ q, Ought s q → duty guarantee s c q) ↔ ∀ w, s.S w → secures c s.S w :=
  ⟨fun h => h s.S (fun _ i => i),fun h _ d w i v k => d v (h w i v k)⟩

def eitherOne : Standard (Bool × Bool) :=
  ⟨fun w => w = (true,false) ∨ w = (false,true), (true,false),.inl rfl⟩
def discretion (c : Bool × Bool → Bool) :=
  (∃ w, sees deliberative c dance w) ∧
  ¬duty deliberative eitherOne c dance ∧ ¬refrain deliberative eitherOne c dance
theorem rotation :
    Ought eitherOne dance ∧ discretion Prod.fst ∧ discretion Prod.snd := by
  simp [discretion,refrain,duty,Ought,eitherOne,sees,secures,dance,
    Bool.forall_bool]

end Comparison

end Philosophy.Arguments.IsOught
end
