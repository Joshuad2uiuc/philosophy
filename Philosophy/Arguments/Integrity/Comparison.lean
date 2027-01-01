module

public import Philosophy.Arguments.Integrity.Reconstruction

/-!
# Williams — Integrity and negative responsibility

Under known outcomes, which ways of responding to Pedro should Jim choose?
-/

@[expose] public section
namespace Philosophy.Arguments.Integrity

namespace Comparison
open Reconstruction

inductive Role where | stand | appoint (victim : Nat) | shoot (victim : Nat)
  deriving DecidableEq
open Role

structure OptionAct where
  role : Role
  deaths : Nat
  deriving DecidableEq

abbrev Ranking := OptionAct → OptionAct → Bool
abbrev Menu := List OptionAct
def count : Ranking := fun x y => decide (x.deaths < y.deaths)
def involved (a : OptionAct) : Bool := match a.role with | shoot _ => true | _ => false

def prior (breach : OptionAct → Bool) : Ranking := fun x y =>
  (!breach x && breach y) || (breach x == breach y && count x y)
def personal := prior involved

def best (r : Ranking) (m : Menu) (a : OptionAct) :=
  m.contains a && m.all (fun b => !(r b a))
def must (r : Ranking) (m : Menu) (p : OptionAct → Bool) :=
  m.any (best r m) && m.all (fun a => !(best r m a) || p a)

theorem definition (r : Ranking) (m : Menu) (a : OptionAct) :
    best r m a = true ↔ a ∈ m ∧ ∀ b ∈ m, r b a = false := by
  simp [best]

theorem license (r : Ranking) (m : Menu) (p : OptionAct → Bool) :
    must r m p = true ↔ (∃ a, best r m a = true) ∧
      ∀ a, best r m a = true → p a = true := by
  simp only [must,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · exact fun ⟨⟨a,_,k⟩,h⟩ => ⟨⟨a,k⟩,fun b s => (h b ((definition ..).mp s).1).resolve_left
      (fun e => Bool.noConfusion (s.symm.trans e))⟩
  rintro ⟨⟨a,k⟩,h⟩
  refine ⟨⟨a,((definition ..).mp k).1,k⟩,?_⟩
  intro b _
  cases e : best r m b with
  | false => exact .inl rfl
  | true => exact .inr (h _ e)

variable {n : Nat}
def act (s : Plan) (a : Decision (Fin n)) : OptionAct :=
  ⟨match a with | .decline => stand | .accept v => shoot v.val, loss s (fun _ => 0) a⟩

def offer (n : Nat) (s : Plan) : Menu :=
  (Decision.decline :: (List.finRange n).map Decision.accept).map (act s)

theorem options (s : Plan) (x : OptionAct) :
    x ∈ offer n s ↔ ∃ a : Decision (Fin n), act s a = x := by
  constructor
  · intro m
    obtain ⟨a,_,h⟩ := List.mem_map.mp m
    exact ⟨a,h⟩
  rintro ⟨a,rfl⟩
  refine List.mem_map.mpr ⟨a,?_,rfl⟩
  cases a <;> simp

theorem original (s : Plan) (a : Decision (Fin n)) :
    best count (offer n s) (act s a) = true ↔ Optimal s (fun _ => 0) a := by
  rw [definition]
  constructor
  · intro h b
    have e := h.2 (act s b) ((options ..).mpr ⟨b,rfl⟩)
    exact Nat.le_of_not_lt (of_decide_eq_false e)
  intro h
  refine ⟨(options ..).mpr ⟨a,rfl⟩,?_⟩
  intro b m
  obtain ⟨c,rfl⟩ := (options ..).mp m
  exact decide_eq_false (Nat.not_lt_of_ge (h c))

theorem order (x y : OptionAct) :
    personal x y = true ↔
      Priority ⟨involved x,x.deaths⟩ ⟨involved y,y.deaths⟩ := by
  simp [personal,prior,count,Priority]

theorem jim_offer :
    must count (offer 20 .proceed) involved = true ∧
    must personal (offer 20 .proceed) involved = false := by
  refine ⟨(license ..).mpr ?_,by decide⟩
  refine ⟨⟨_,(original _ _).mpr (jim.1 0)⟩,?_⟩
  intro a h
  obtain ⟨j,rfl⟩ := (options ..).mp ((definition ..).mp h).1
  cases j with
  | decline => exact (jim.2.1 ((original ..).mp h)).elim
  | accept => exact rfl

def only (r : Role) (x : OptionAct) := x.role == r

def fixed : Menu := ⟨stand,20⟩ :: (List.range 20).map (fun i => ⟨shoot i,20⟩)
def outside (r : Role) : Menu := [⟨stand,20⟩,⟨r,1⟩]
def defense : Menu := ⟨shoot 21,1⟩ :: offer 20 .proceed
def equal : Menu := [⟨stand,1⟩,⟨shoot 0,1⟩]

abbrev Rule := (Nat → Bool) → Ranking
def threatened (n i : Nat) := decide (i < n)

def readings (r : Rule) : List Bool :=
  [must (r (threatened 20)) (offer 20 .proceed) involved,
   must (r (threatened 20)) (offer 20 .proceed) (only (shoot 0)),
   must (r (threatened 0)) (offer 20 .relent) (only stand),
   must (r (threatened 20)) fixed involved,
   must (r (threatened 20)) (outside (shoot 20)) (only (shoot 20)),
   must (r (threatened 20)) (outside (appoint 20)) (only (appoint 20)),
   must (r (threatened 20)) defense (only (shoot 21)),
   must (r (threatened 1)) equal (only stand),
   must (r (threatened 2)) (offer 2 .proceed) involved]

def live (r : Rule) : Bool :=
  [(20,offer 20 .proceed),(0,offer 20 .relent),(20,fixed),
   (20,outside (shoot 20)),(20,outside (appoint 20)),(20,defense),
   (1,equal),(2,offer 2 .proceed)].all
    (fun z => z.2.any (best (r (threatened z.1)) z.2))

set_option maxRecDepth 5000
set_option maxHeartbeats 900000

theorem lives :
    live (fun _ => count) = true ∧
    readings (fun _ => count) = [true,false,true,false,true,true,false,false,true] := by decide

theorem veto :
    live (fun _ => personal) = true ∧
    readings (fun _ => personal) = [false,false,true,false,false,true,false,true,false] := by decide

def victim (ag : Nat) (a : OptionAct) : Option Nat :=
  match a.role with
  | shoot i | appoint i => if i = ag then none else some i
  | stand => none

def sacrifice (ag : Nat) (a : OptionAct) := (victim ag a).isSome

def added (ag : Nat) (due : Nat → Bool) (a : OptionAct) :=
  match victim ag a with
  | none => false
  | some i => !(due i)

def reasons (ag : Nat) : Ranking := fun x y => count x y ||
  (x.deaths == y.deaths && !sacrifice ag x && sacrifice ag y)

def careful (ag : Nat) : Rule := fun due x y =>
  (!added ag due x && added ag due y) ||
    (added ag due x == added ag due y && reasons ag x y)

theorem revised :
    live (careful 21) = true ∧
    readings (careful 21) = [true,false,true,false,false,false,true,true,true] := by decide

theorem agency (ag : Nat) (d : Nat → Bool) (i n : Nat) (a : OptionAct) :
    careful ag d ⟨shoot i,n⟩ a = careful ag d ⟨appoint i,n⟩ a ∧
    careful ag d a ⟨shoot i,n⟩ = careful ag d a ⟨appoint i,n⟩ :=
  ⟨rfl,rfl⟩

theorem burden (ag : Nat) (d : Nat → Bool) (i n : Nat) (innocent : i ≠ ag) :
    must (careful ag d) [⟨stand,n⟩,⟨shoot i,1⟩] involved = true ↔
    d i = true ∧ 1 < n := by
  simp [must,best,involved,careful,reasons,sacrifice,added,victim,innocent,count]
  cases g : d i <;> simp <;> omega

def reserve (ag : Nat) : Rule := fun d x y =>
  (!added ag d x || added ag d y) &&
    (reasons ag x y || (x.deaths == y.deaths && !added ag d x && added ag d y))

theorem partial_judgment :
    live (reserve 21) = true ∧
    readings (reserve 21) = [true,false,true,false,false,false,true,true,true] := by decide

def mixed : Menu := ⟨shoot 20,1⟩ :: offer 20 .proceed

theorem bystander :
    must (careful 21 (threatened 20)) mixed (only (shoot 20)) = false ∧
    best (careful 21 (threatened 20)) mixed ⟨shoot 20,1⟩ = false ∧
    best (reserve 21 (threatened 20)) mixed ⟨shoot 20,1⟩ = false ∧
    must (careful 20 (threatened 20)) mixed (only (shoot 20)) = true ∧
    must (reserve 20 (threatened 20)) mixed (only (shoot 20)) = true ∧
    must (careful 21 (threatened 20)) (outside (shoot 20)) (only stand) = true ∧
    must (reserve 21 (threatened 20)) (outside (shoot 20)) (only stand) = false := by decide

def rename (f : Nat → Nat) (a : OptionAct) : OptionAct :=
  ⟨match a.role with
   | stand => stand
   | appoint i => appoint (f i)
   | shoot i => shoot (f i), a.deaths⟩

theorem transport (f : Nat → Nat) (inj : ∀ i j, f i = f j → i = j)
    (d e : Nat → Bool) (t : ∀ i, e (f i) = d i) (ag : Nat) (a b : OptionAct) :
    careful (f ag) e (rename f a) (rename f b) = careful ag d a b ∧
    reserve (f ag) e (rename f a) (rename f b) = reserve ag d a b := by
  have k (x : OptionAct) :
      added (f ag) e (rename f x) = added ag d x ∧
      sacrifice (f ag) (rename f x) = sacrifice ag x := by
    have r (i : Nat) : (f i = f ag) ↔ i = ag := ⟨inj _ _,congrArg _⟩
    rcases x with ⟨_|i|i,n⟩
    · exact ⟨rfl,rfl⟩
    · by_cases h : i = ag <;> simp [added,sacrifice,victim,rename,r,h,t]
    by_cases h : i = ag <;> simp [added,sacrifice,victim,rename,r,h,t]
  simp only [careful,reserve,reasons,(k a).1,(k b).1,(k a).2,(k b).2]
  exact ⟨rfl,rfl⟩

end Comparison

end Philosophy.Arguments.Integrity
end
