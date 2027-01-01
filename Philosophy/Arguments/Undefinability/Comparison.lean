module

public import Philosophy.Arguments.Undefinability.Reconstruction

/-!
# Tarski — The undefinability of truth

Can the indicated truth or falsity verdict be warranted for the sentence?
-/

@[expose] public section
namespace Philosophy.Arguments.Undefinability

namespace Comparison

abbrev V := Option Bool
abbrev Assignment := V × V
inductive Clause where
  | repeatIt
  | otherFalse (extraTrue : Bool)
  | eitherWay

def evaluate : Clause → Bool → Bool
  | .repeatIt, x => x
  | .otherFalse b, x => !(b || x)
  | .eitherWay, x => x || (!x)

def kleene (c : Clause) (x : V) : V :=
  match x with
  | some v => some (evaluate c v)
  | none => if let .otherFalse true := c then some false else none

abbrev Step := Clause → V → V
def start : Assignment := (none,none)
def jump (e : Step) (d n : Bool) (a : Assignment) : Assignment :=
  (e (.otherFalse n) a.2,e (.otherFalse d) a.1)
def stage (e : Step) (d n : Bool) : Nat → Assignment
  | 0 => start
  | t+1 => jump e d n (stage e d n t)
def self (e : Step) (c : Clause) : Nat → V
  | 0 => none
  | t+1 => e c (self e c t)

def denial := Clause.otherFalse false
def solved (d n a b : Bool) :=
  a = evaluate (.otherFalse n) b ∧ b = evaluate (.otherFalse d) a

def unanimous (ok : Bool → Prop) (c : Clause) (v : Bool) :=
  (∃ b, ok b) ∧ ∀ b, ok b → evaluate c b = v
def fixed (c : Clause) (v : Bool) := v = evaluate c v
def leftValues (d n a : Bool) := ∃ b, solved d n a b

theorem total : ¬ ∃ b, fixed denial b := by
  rintro ⟨b,h⟩
  cases b <;> cases h

theorem classical_self :
    unanimous (fun x => x = false) denial true ∧
    ¬ unanimous (fixed denial) .repeatIt false ∧
    ¬ unanimous (fixed .repeatIt) .repeatIt true ∧
    ¬ unanimous (fixed denial) .eitherWay true := by
  simp [unanimous,fixed,Bool.forall_bool,denial,evaluate]

theorem classical_pair :
    unanimous (leftValues true false) .repeatIt true ∧
    unanimous (fun b => ∃ a, solved false true a b) .repeatIt true ∧
    unanimous (leftValues true true) .repeatIt false ∧
    unanimous (fun b => ∃ a, solved true true a b) .repeatIt false ∧
    (∀ v, ¬ unanimous (leftValues false false) .repeatIt v) ∧
    unanimous (leftValues false false) .eitherWay true := by
  simp [unanimous,leftValues,solved,Bool.forall_bool,evaluate]

def handles (e : Step) :=
  (∀ c v, e c (some v) = some (evaluate c v)) ∧
  e denial none = none ∧ e .repeatIt none = none ∧
  e (.otherFalse true) none = some false

theorem local_step : handles kleene := ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

theorem unset (e : Step) (h : handles e) (t : Nat) :
    e denial (some false) = some true ∧
    self e denial t = none ∧ self e .repeatIt t = none ∧ stage e false false t = start := by
  induction t with
  | zero => exact ⟨h.1 _ _,rfl,rfl,rfl⟩
  | succ t ih =>
    refine ⟨h.1 _ _,?_⟩
    simp only [self,stage,ih.2.1,ih.2.2.1,ih.2.2.2,jump,start]
    exact ⟨h.2.1,h.2.2.1,Prod.ext h.2.1 h.2.1⟩

theorem anchored (e : Step) (h : handles e) (t : Nat) :
    stage e true false 1 = (none,some false) ∧
    stage e false true 1 = (some false,none) ∧
    stage e true false (t+2) = (some true,some false) ∧
    stage e false true (t+2) = (some false,some true) ∧
    stage e true true (t+1) = (some false,some false) := by
  have a : stage e true false 1 = (none,some false) := Prod.ext h.2.1 h.2.2.2
  have b : stage e false true 1 = (some false,none) := Prod.ext h.2.2.2 h.2.1
  refine ⟨a,b,?_⟩
  induction t with
  | zero =>
    rw [stage,a,stage,b]
    exact ⟨Prod.ext (h.1 _ _) h.2.2.2,Prod.ext h.2.2.2 (h.1 _ _),Prod.ext h.2.2.2 h.2.2.2⟩
  | succ t ih =>
    rw [stage,ih.1,stage,ih.2.1,stage,ih.2.2]
    simp [jump,h.1,evaluate]

theorem missing (t : Nat) :
    kleene .eitherWay (self kleene denial t) = none ∧
    kleene .eitherWay (stage kleene false false t).1 = none := by
  rw [(unset _ local_step t).2.1,(unset _ local_step t).2.2.2]
  exact ⟨rfl,rfl⟩

def super (c : Clause) (x : V) := match x with
  | some v => some (evaluate c v)
  | none =>
    if evaluate c true = evaluate c false then some (evaluate c true) else none

def extendsAt (x : V) (v : Bool) := x = none ∨ x = some v

theorem extension (c : Clause) (x : V) (v : Bool) :
    super c x = some v ↔ unanimous (extendsAt x) c v := by
  cases x with
  | none =>
    simp [super,unanimous,extendsAt,Bool.forall_bool]
    grind
  | some b => simp [super,unanimous,extendsAt]

theorem super_step : handles super := ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

theorem compound (t : Nat) :
    super .eitherWay (self super denial t) = some true ∧
    super .eitherWay (stage super false false t).1 = some true := by
  rw [(unset _ super_step t).2.1,(unset _ super_step t).2.2.2]
  exact ⟨rfl,rfl⟩

theorem clash (r : Reconstruction.Library) (n : Nat) (p : Reconstruction.Form)
    (h : Reconstruction.Legal n 1 p) :
    ¬ Reconstruction.Correct r n p ∧ ¬ ∃ b, fixed denial b := ⟨Reconstruction.undefinable r h,total⟩

abbrev Report := Bool → Bool → Bool
def forces (a : Assignment) (r : Report) (v : Bool) :=
  ∀ x y, extendsAt a.1 x → extendsAt a.2 y → r x y = v

theorem unrestricted (t : Nat) (r : Report) (v : Bool) :
    forces (stage super false false t) r v ↔ ∀ x y, r x y = v := by
  rw [(unset _ super_step t).2.2.2]
  simp [forces,start,extendsAt]

theorem joint (t : Nat) :
    (∃ x y, solved false false x y) ∧
    (∀ x y, solved false false x y → (x || y) = true) ∧
    (∀ v, ¬ forces (stage super false false t) (fun x y => x || y) v) ∧
    forces (stage super false false t) (fun x _ => x || !x) true := by
  refine ⟨⟨true,false,rfl,rfl⟩,?_,?_,?_⟩
  · simp [Bool.forall_bool,solved,evaluate]
  · intro v h
    have e := (unrestricted _ _ _).mp h
    have bad : true = false := (e true false).trans (e false false).symm
    contradiction
  · exact (unrestricted _ _ _).mpr (fun x _ => by cases x <;> rfl)

theorem collapse (d n : Bool) (a : d = true ∨ n = true) (t : Nat) (r : Report) (v : Bool) :
    forces (stage super d n (t+2)) r v ↔ ∀ x y, solved d n x y → r x y = v := by
  obtain ⟨_,_,l,b,k⟩ := anchored _ super_step t
  cases d <;> cases n
  · simp at a
  · rw [b]
    simp [forces,extendsAt,solved,evaluate]
  · rw [l]
    simp [forces,extendsAt,solved,evaluate]
  · rw [(anchored _ super_step (t+1)).2.2.2.2]
    simp [forces,extendsAt,solved,evaluate]

end Comparison

end Philosophy.Arguments.Undefinability
end
