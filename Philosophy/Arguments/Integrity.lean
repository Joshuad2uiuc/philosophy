module

public import Philosophy.Arguments.Integrity.Readings
public import Philosophy.Arguments.Integrity.Comparison

/-!
# Williams — Integrity and negative responsibility

Fate under refusal sets the comparison only if refusal is the sole way to avoid participating
in a killing, or every threatened person still dies under the other such responses.
-/

@[expose] public section
namespace Philosophy.Arguments.Integrity

namespace Revision
open Comparison

open Role
-- The replacement compares refusal with other ways of not participating.
abbrev Fate := Nat → Bool
def retained (refusal : Fate) (other : List Fate) : Fate :=
  fun i => refusal i && other.all (fun fate => fate i)
def compare (policy : Rule) (other : List Fate) : Rule :=
  fun d => policy (retained d other)

theorem quantifier (refusal : Fate) (others : List Fate) (i : Nat) :
    retained refusal others i = true ↔ ∀ f ∈ refusal :: others, f i = true := by
  simp [retained]

theorem no_change (policy : Rule) :
    compare policy [] = policy := by
  have e (f : Fate) : retained f [] = f := by funext i; simp [retained]
  funext d
  exact congrArg policy (e d)

theorem historical :
    live (compare (reserve 21) []) = true ∧
    readings (compare (reserve 21) []) =
      [true,false,true,false,false,false,true,true,true] ∧
    live (compare (careful 21) []) = true ∧
    readings (compare (careful 21) []) =
      [true,false,true,false,false,false,true,true,true] := by
  rw [no_change,no_change]
  exact ⟨partial_judgment.1,partial_judgment.2,revised⟩

def dispatch (i n m : Nat) : Menu :=
  [⟨stand,n⟩,⟨stand,m⟩,⟨appoint i,1⟩]

theorem reduced (d : Fate) (ag i n m : Nat) (ha : i ≠ ag) :
    must (reserve ag d) (dispatch i n m) (only (appoint i)) = true ↔
      d i = true ∧ 1 < n ∧ 1 < m := by
  simp [must,best,dispatch,only,reserve,reasons,sacrifice,added,victim,count,ha]
  cases e : d i <;> simp <;> omega

theorem sharper (d : Fate) (ag i n m : Nat) (ha : i ≠ ag) :
    must (careful ag d) (dispatch i n m) (only (appoint i)) = true ↔
      d i = true ∧ 1 < n ∧ 1 < m := by
  simp [must,best,dispatch,only,careful,reasons,sacrifice,added,victim,count,ha]
  cases e : d i <;> simp <;> omega

theorem condition (refusal reassign : Fate) (ag i n m : Nat) (ha : i ≠ ag) :
    must (compare (reserve ag) [reassign] refusal) (dispatch i n m) (only (appoint i)) = true ↔
      refusal i = true ∧ reassign i = true ∧ 1 < n ∧ 1 < m := by
  rw [compare,reduced _ _ _ _ _ ha]
  simp [retained,and_assoc]

def reassign (saved : Nat) : Fate := fun x => threatened 6 x && x != saved
def orderA (rule : Rule) :=
  must (rule (threatened 6)) (dispatch 0 6 5) (only (appoint 0))
def losing (f : Fate) := (List.range 6).filter f

theorem roster :
    losing (threatened 6) = [0,1,2,3,4,5] ∧
    losing (reassign 1) = [0,2,3,4,5] ∧ losing (reassign 0) = [1,2,3,4,5] ∧
    losing (fun x => x == 0) = [0] := by decide

theorem pooled :
    orderA (reserve 6) = true ∧ orderA (careful 6) = true ∧
    orderA (fun _ => count) = true := by decide

theorem difference :
    orderA (compare (reserve 6) [reassign 1]) = true ∧
    orderA (compare (reserve 6) [reassign 0]) = false ∧
    best (compare (reserve 6) [reassign 0] (threatened 6)) (dispatch 0 6 5) ⟨stand,5⟩ = true ∧
    best (compare (reserve 6) [reassign 0] (threatened 6)) (dispatch 0 6 5) ⟨appoint 0,1⟩ = true ∧
    best (compare (careful 6) [reassign 0] (threatened 6)) (dispatch 0 6 5) ⟨appoint 0,1⟩ = false :=
  by decide

-- One record supplies the role, the option's toll and the victims' identities.
structure Response where
  role : Role
  dead : List Nat

def consistent (a : Response) : Prop :=
  a.dead.Nodup ∧ match a.role with
    | stand => True
    | shoot i | appoint i => i ∈ a.dead
def passive (a : Response) := a.role == stand
def action (a : Response) : OptionAct := ⟨a.role,a.dead.length⟩
def inevitable (m : List Response) : Fate :=
  fun i => (m.any passive) && m.all (fun a => !passive a || a.dead.contains i)

theorem real_options (m : List Response) (i : Nat) :
    inevitable m i = true ↔ (∃ a ∈ m, a.role = stand) ∧
      ∀ a ∈ m, a.role = stand → i ∈ a.dead := by
  simp [inevitable,passive]
  grind

def endorse (m : List Response) :=
  must (reserve 6 (inevitable m)) (m.map action) (only (appoint 0))

def refuse : Response := ⟨stand,[0,1,2,3,4,5]⟩
def order : Response := ⟨appoint 0,[0]⟩
def leaveB : Response := ⟨stand,[0,2,3,4,5]⟩
def leaveA : Response := ⟨stand,[1,2,3,4,5]⟩
def viaB : Response := ⟨appoint 1,[1,2,3,4,5]⟩
def base := [refuse,leaveB,order]

theorem viable :
    consistent refuse ∧ consistent order ∧ consistent leaveA ∧ consistent leaveB ∧
    consistent viaB := by
  simp [consistent,refuse,order,leaveA,leaveB,viaB]

theorem coherent :
    endorse base = true ∧ endorse [refuse,leaveA,order] = false ∧
    endorse (leaveA :: base) = false ∧ endorse (leaveB :: base) = true ∧
    (leaveA :: base).map action = (leaveB :: base).map action ∧
    inevitable (leaveA :: base) 0 = false ∧ inevitable (leaveB :: base) 0 = true ∧
    inevitable (viaB :: base) 0 = true ∧ endorse (viaB :: base) = true := by decide

theorem only_refusal (a : Response) (m : List Response) (h : a.role = stand)
    (others : ∀ b ∈ m, b.role ≠ stand) :
    inevitable (a :: m) = fun i => a.dead.contains i := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [real_options]
  simp [h]
  grind

def originalMenu : List Response :=
  ⟨stand,List.range 20⟩ :: (List.range 20).map (fun i => ⟨shoot i,[i]⟩)
theorem jim_returns :
    inevitable originalMenu = threatened 20 ∧
    originalMenu.map action = offer 20 .proceed ∧
    must (reserve 21 (inevitable originalMenu)) (originalMenu.map action) involved = true := by
  have old : inevitable originalMenu = threatened 20 := by
    unfold originalMenu
    rw [only_refusal _ _ rfl (by simp)]
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [threatened]
  rw [old]
  exact ⟨rfl,by decide,by decide⟩

end Revision

end Philosophy.Arguments.Integrity
end
