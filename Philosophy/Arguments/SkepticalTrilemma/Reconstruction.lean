module

public import Std
import Philosophy.Logic.Paths

/-!
# Agrippa — The skeptical trilemma

Can a demand for reasons end with an independently warranted premise, or is any such stop open
to a fresh challenge?
-/

@[expose] public section
namespace Philosophy.Arguments.SkepticalTrilemma

namespace Reconstruction
variable {P : Type}

-- N x y says that this defence of x requires y. All listed reasons are needed.
inductive Reach (N : P → P → Prop) (x : P) : P → Prop where
  | here : Reach N x x
  | step {y z : P} : Reach N x y → N y z → Reach N x z

def leaf (N : P → P → Prop) (x : P) : Prop := ∀ y, ¬ N x y
def stop (N : P → P → Prop) (x : P) : Prop := ∃ y, Reach N x y ∧ leaf N y
def cycle (N : P → P → Prop) (x : P) : Prop :=
  ∃ y z, Reach N x y ∧ N y z ∧ Reach N z y
def chain (N : P → P → Prop) (x : P) (f : Nat → P) : Prop :=
  f 0 = x ∧ ∀ n, N (f n) (f (n+1))
def regress (N : P → P → Prop) (x : P) : Prop :=
  ∃ f, chain N x f ∧ ∀ i j, i < j → f i ≠ f j
def lower (N : P → P → Prop) (y x : P) : Prop := N x y

variable {N : P → P → Prop} {x y z : P}

private theorem reach_iff : Reach N x y ↔ Relation.ReflTransGen N x y :=
  Logic.Paths.directed Reach.rec

theorem join (a : Reach N x y) (b : Reach N y z) : Reach N x z :=
  reach_iff.mpr ((reach_iff.mp a).trans (reach_iff.mp b))

theorem along (a : Acc (lower N) x) (r : Reach N x y) : Acc (lower N) y :=
  Logic.Paths.forward (p := Acc (lower N)) (reach_iff.mp r) (fun _ _ e h => h.inv e) a

theorem reaches_stop (a : Acc (lower N) x) : stop N x := by
  induction a with
  | intro x _ ih =>
    by_cases child : ∃ y, N x y
    · obtain ⟨y,h⟩ := child
      obtain ⟨z,r,t⟩ := ih y h
      exact ⟨z,join (.step .here h) r,t⟩
    · exact ⟨x,.here,fun y h => child ⟨y,h⟩⟩

theorem no_return (a : Acc (lower N) x) : ∀ y, N x y → ¬ Reach N y x := by
  induction a with
  | intro x _ ih =>
    intro y h r
    have flip : ∀ u v, Reach N u v → u = v ∨ ∃ z, N u z ∧ Reach N z v := by
      intro u v path
      induction reach_iff.mp path using Relation.ReflTransGen.head_induction_on with
      | refl => exact .inl rfl
      | head edge rest _ => exact .inr ⟨_, edge, reach_iff.mpr rest⟩
    rcases flip y x r with rfl | ⟨z,e,rest⟩
    · exact ih y h y h .here
    · exact ih y h z e (.step rest h)

theorem no_cycle (a : Acc (lower N) x) : ¬ cycle N x := by
  rintro ⟨y,z,r,e,back⟩
  exact no_return (along a r) z e back

theorem no_chain (a : Acc (lower N) x) : ∀ f, ¬chain N x f := by
  induction a with
  | intro x _ ih =>
    rintro f ⟨rfl,edges⟩
    exact ih _ (edges 0) (fun n => f (n+1)) ⟨rfl,fun n => edges (n+1)⟩

-- Classical choice supplies a continuing challenge at every inaccessible node.
theorem has_chain (bad : ¬Acc (lower N) x) : ∃ f, chain N x f := by
  let U := {u : P // ¬Acc (lower N) u}
  have more (u : U) : ∃ v : U, N u.val v.val := by
    apply Classical.byContradiction
    intro h
    apply u.property
    apply Acc.intro
    intro v e
    exact Classical.byContradiction (fun hv => h ⟨⟨v,hv⟩,e⟩)
  let path : Nat → U := Nat.rec ⟨x,bad⟩ (fun _ u => Classical.choose (more u))
  exact ⟨fun n => (path n).val,rfl,fun n => Classical.choose_spec (more (path n))⟩

theorem segment {f : Nat → P} (h : chain N x f) {i j : Nat} (ij : i ≤ j) :
    Reach N (f i) (f j) := by
  induction ij with
  | refl => exact .here
  | step _ ih => exact .step ih (h.2 _)

theorem obstruction : ¬Acc (lower N) x ↔ cycle N x ∨ regress N x := by
  constructor
  · intro h
    obtain ⟨f,c⟩ := has_chain h
    by_cases dup : ∃ i j, i < j ∧ f i = f j
    · obtain ⟨i,j,ij,eq⟩ := dup
      have start := segment c (Nat.zero_le i)
      rw [c.1] at start
      exact .inl ⟨f i,f (i+1),start,c.2 i,eq.symm ▸ segment c ij⟩
    · exact .inr ⟨f,c,fun i j ij eq => dup ⟨i,j,ij,eq⟩⟩
  · rintro (loop | ⟨f,c,_⟩) a
    · exact no_cycle a loop
    · exact no_chain a f c

theorem trilemma (R : P → P → Prop) (p : P) :
    stop R p ∨ cycle R p ∨ regress R p := by
  by_cases a : Acc (lower R) p
  · exact .inl (reaches_stop a)
  · exact .inr (obstruction.mp a)

-- The disjunction becomes exclusive when each challenge has at most one answer.
def single (R : P → P → Prop) : Prop := ∀ u v w, R u v → R u w → v = w

theorem locate {f : Nat → P} (one : single N) (c : chain N x f) {i : Nat}
    (r : Reach N (f i) y) : ∃ j, i ≤ j ∧ f j = y := by
  induction r with
  | here => exact ⟨i,Nat.le_refl _,rfl⟩
  | step _ edge ih =>
    obtain ⟨j,ij,rfl⟩ := ih
    exact ⟨j+1,Nat.le_succ_of_le ij,one _ _ _ (c.2 j) edge⟩

theorem exclusive (one : single N) :
    (stop N x → ¬(cycle N x ∨ regress N x)) ∧ (cycle N x → ¬regress N x) := by
  constructor
  · rintro ⟨y,r,last⟩ bad
    obtain ⟨f,c⟩ := has_chain (obstruction.mpr bad)
    obtain ⟨j,_,eq⟩ := locate one c (i := 0) (c.1.symm ▸ r)
    exact last (f (j+1)) (eq ▸ c.2 j)
  · rintro ⟨u,v,path,e,back⟩ ⟨f,c,fresh⟩
    obtain ⟨i,_,eq⟩ := locate one c (i := 0) (c.1.symm ▸ path)
    have ev : f (i+1) = v := one _ _ _ (c.2 i) (eq.symm ▸ e)
    obtain ⟨j,lt,eq'⟩ := locate one c (i := i+1) (ev.symm ▸ back)
    exact fresh i j lt (eq.trans eq'.symm)

-- B records independent entitlement at leaves. A branch needs at least one
-- reason, and each dependency has to succeed on its own defence.
inductive grounded (R : P → P → Prop) (B : P → Prop) : P → Prop where
  | basic {u : P} : leaf R u → B u → grounded R B u
  | infer {u : P} : (∃ v, R u v) → (∀ v, R u v → grounded R B v) → grounded R B u

def assumptionAt (R : P → P → Prop) (B : P → Prop) (p : P) : Prop :=
  ∃ q, Reach R p q ∧ leaf R q ∧ ¬B q
variable {B : P → Prop}

theorem grounded_accessible (g : grounded N B x) : Acc (lower N) x := by
  induction g with
  | basic endpt _ => exact .intro _ (fun v h => (endpt v h).elim)
  | infer _ _ ih => exact .intro _ ih

theorem inherited (g : grounded N B x) (r : Reach N x y) : grounded N B y := by
  induction r with
  | here => exact g
  | step _ e ih =>
    cases ih with
    | basic endpt _ => exact (endpt _ e).elim
    | infer _ grounds => exact grounds _ e

theorem no_assumption (g : grounded N B x) : ¬assumptionAt N B x := by
  rintro ⟨y,r,endpt,denied⟩
  cases inherited g r with
  | basic _ b => exact denied b
  | infer ex _ =>
    obtain ⟨v,h⟩ := ex
    exact endpt v h

theorem construct (a : Acc (lower N) x) (ok : ¬assumptionAt N B x) : grounded N B x := by
  induction a with
  | intro u _ ih =>
    by_cases child : ∃ v, N u v
    · refine .infer child ?_
      intro v h
      apply ih v h
      rintro ⟨w,path,endpt,denied⟩
      exact ok ⟨w,join (.step .here h) path,endpt,denied⟩
    · have endpt : leaf N u := fun v h => child ⟨v,h⟩
      exact .basic endpt (Classical.byContradiction (fun hn => ok ⟨u,.here,endpt,hn⟩))

theorem failure_iff :
    ¬grounded N B x ↔ assumptionAt N B x ∨ cycle N x ∨ regress N x := by
  constructor
  · intro h
    by_cases bad : assumptionAt N B x
    · exact .inl bad
    · exact .inr (obstruction.mp fun a => h (construct a bad))
  · rintro (bad | other) g
    · exact no_assumption g bad
    · exact obstruction.mpr other (grounded_accessible g)

theorem demand_proof (R : P → P → Prop) (p : P) : ¬grounded R (fun _ => False) p := by
  intro g
  obtain ⟨q,path,endpt⟩ := reaches_stop (grounded_accessible g)
  exact no_assumption g ⟨q,path,endpt,id⟩

-- Diogenes' pores and emanations. An independent observation ends one defence.
inductive Claim where
  | pores | emanations
open Claim
def mutualSupport (x y : Claim) : Prop := x ≠ y
def observe (x y : Claim) : Prop := x = pores ∧ y = emanations

theorem borrowed_credit : cycle mutualSupport pores ∧ ¬stop mutualSupport pores ∧
    ¬grounded mutualSupport (fun _ => True) pores := by
  have c : cycle mutualSupport pores :=
    ⟨pores,emanations,.here,(by intro h; cases h), .step .here (by intro h; cases h)⟩
  refine ⟨c,?_,failure_iff.mpr (.inr (.inl c))⟩
  rintro ⟨u,_,endpt⟩
  cases u with
  | pores => exact endpt emanations (by intro h; cases h)
  | emanations => exact endpt pores (by intro h; cases h)

theorem observation_iff (b : Claim → Prop) : grounded observe b pores ↔ b emanations := by
  constructor
  · intro g
    have last : leaf observe emanations := fun _ h => by cases h.1
    exact Classical.byContradiction fun h =>
      no_assumption g ⟨_,.step .here ⟨rfl,rfl⟩,last,h⟩
  · intro h
    refine .infer ⟨emanations,rfl,rfl⟩ ?_
    rintro _ ⟨_,rfl⟩
    exact .basic (fun _ e => by cases e.1) h

def next (m n : Nat) : Prop := n = m+1

theorem infinitist : regress next 0 ∧ ¬cycle next 0 ∧ ¬stop next 0 ∧
    (∀ n, ∃ m, next n m) ∧ ¬grounded next (fun _ => True) 0 := by
  have inf : regress next 0 := ⟨id,⟨rfl,fun _ => rfl⟩,fun _ _ h => Nat.ne_of_lt h⟩
  refine ⟨inf,?_,?_,fun n => ⟨n+1,rfl⟩,failure_iff.mpr (.inr (.inr inf))⟩
  · rintro ⟨y,z,_,e,back⟩
    have inc : ∀ m n, Reach next m n → m ≤ n := by
      intro m n path
      induction path with
      | here => exact Nat.le_refl _
      | step _ step ih => rw [show _ = _ + 1 from step]; exact Nat.le_succ_of_le ih
    exact Nat.not_lt_of_ge (inc z y back) (show y < z from e.symm ▸ Nat.lt_succ_self y)
  · rintro ⟨y,_,endpt⟩
    exact endpt (y+1) rfl

-- A root may require all finite countdowns without having any infinite branch.
def fan : Option Nat → Option Nat → Prop
  | none, some _ => True
  | some (n+1), some m => n = m
  | _, _ => False

theorem unbounded_grounded :
    grounded fan (fun x => x = some 0) none ∧
    ¬∃ height : Option Nat → Nat, ∀ u v, fan u v → height v < height u := by
  constructor
  · have child : ∀ n : Nat, grounded fan (fun x => x = some 0) (some n) := by
      intro n
      induction n with
      | zero => exact .basic (by intro v; cases v <;> simp [fan]) rfl
      | succ n ih =>
        refine .infer ⟨some n,rfl⟩ ?_
        intro v h
        cases v with
        | none => exact False.elim h
        | some m => exact (show n = m from h) ▸ ih
    refine .infer ⟨some 0,trivial⟩ ?_
    intro v h
    cases v with
    | none => exact False.elim h
    | some m => exact child m
  · rintro ⟨height,lt⟩
    have bound : ∀ n : Nat, n ≤ height (some n) := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.lt_of_le_of_lt ih (lt (some (n+1)) (some n) rfl)
    exact Nat.not_lt_of_ge (bound (height none)) (lt none (some (height none)) trivial)

end Reconstruction

end Philosophy.Arguments.SkepticalTrilemma
end
