module

public import Philosophy.Arguments.ParetianLiberal.Reconstruction

/-!
# Sen — The impossibility of a Paretian liberal

Which rankings can close the cycle, and what would settle this particular book case?
-/

@[expose] public section
namespace Philosophy.Arguments.ParetianLiberal

namespace Comparison
open Reconstruction

open Book
abbrev B := Profile Bool Book
def personal (p : B) := p false neither first ∧ p true second neither
def honors (p : B) (r : Relation Book) :=
  (∀ x y, AllPrefer p x y → r x y) ∧
  (p false neither first → r neither first) ∧ (p false first neither → r first neither) ∧
  (p true neither second → r neither second) ∧ (p true second neither → r second neither)
def feasible (p : B) := ∃ r, honors p r ∧ Chooses r
def scale : Book → Nat | first => 0 | neither => 1 | second => 2
def ranking (x y : Book) := scale y < scale x

theorem boundary {p : B} (ord : Ordered p) (h : personal p) :
    feasible p ↔ ¬AllPrefer p first second := by
  have x : ¬p false first neither :=
    fun k => (ord false).1.1 _ ((ord false).1.2 _ _ _ h.1 k)
  have y : ¬p true neither second :=
    fun k => (ord true).1.1 _ ((ord true).1.2 _ _ _ h.2 k)
  constructor
  · rintro ⟨r,w,t⟩ c
    exact cycle (w.2.1 h.1) (w.2.2.2.2 h.2) (fun _ => w.1 _ _ c)
      (fun e => (e rfl).elim) t
  intro n
  refine ⟨ranking,⟨?_,fun _ => by unfold ranking; decide,fun k => (x k).elim,
    fun k => (y k).elim,fun _ => by unfold ranking; decide⟩,has_choice ?_⟩
  · intro i j k
    cases i <;> cases j <;> first
      | exact ((ord false).1.1 _ (k false)).elim
      | exact (n k).elim
      | exact (x (k false)).elim
      | exact (y (k true)).elim
      | unfold ranking; decide
  exact ⟨fun _ => Nat.lt_irrefl _,fun _ _ _ i j => Nat.lt_trans j i⟩

-- A proposal records a higher-rated ordering. Adoption is separate.
structure Change where
  start : Bool
  best : Bool
  adopt : Bool
inductive View where | privateGoods | ideal | adopted deriving DecidableEq
open View
def select (v : View) (c : Change) := match v with
  | privateGoods => c.start
  | ideal => c.best
  | adopted => if c.adopt then c.best else c.start

def earlier (i : Bool) (s : Book) :=
  match i, s with
  | false, neither | true, first => 2
  | false, first | true, second => 1
  | false, second | true, neither => 0
def ballots (x y : Bool) : B := scored fun i =>
  if (if i then y else x) then scale else earlier i
def go (v : View) (a b : Change) := ballots (select v a) (select v b)
def protectedAgreement (p : B) :=
  AllPrefer p neither first ∧ AllPrefer p second neither
def fixed (b : Bool) : Change := ⟨b,b,false⟩
def invite (b : Bool) : Change := ⟨false,true,b⟩
def back : Change := ⟨true,false,true⟩
def guarantee (v : View) := ∀ b, feasible (go v (fixed false) (invite b))
def conflict (p : B) :=
  ∀ r, honors p r → r neither first ∧ r first second ∧ r second neither ∧ ¬Chooses r

theorem outcomes (x y : Bool) :
    Ordered (ballots x y) ∧ personal (ballots x y) ∧
    (AllPrefer (ballots x y) first second ↔ x = false ∧ y = false) ∧
    (AllPrefer (ballots x y) second first ↔ x = true ∧ y = true) ∧
    (protectedAgreement (ballots x y) ↔ x = true ∧ y = true) := by
  refine ⟨admissible _,?_⟩
  cases x <;> cases y <;>
    simp [personal,protectedAgreement,AllPrefer,ballots,scored,earlier,scale]

theorem comparison (x y : Bool) :
    (feasible (ballots x y) ↔ x = true ∨ y = true) ∧
    (conflict (ballots x y) ↔ x = false ∧ y = false) := by
  have k := outcomes x y
  have e := boundary k.1 k.2.1
  rw [k.2.2.1] at e
  refine ⟨by grind,?_⟩
  constructor
  · intro h
    exact Classical.byContradiction fun n => by
      obtain ⟨r,w,t⟩ := e.mpr n
      exact (h r w).2.2.2 t
  intro u r g
  exact ⟨g.2.1 k.2.1.1,g.1 _ _ (k.2.2.1.mpr u),g.2.2.2.2 k.2.1.2,
    fun z => e.mp ⟨r,g,z⟩ u⟩

theorem replay (v : View) :
    conflict (go v (fixed false) (fixed false)) ∧
    (feasible (go v (fixed false) (invite false)) ↔ v = ideal) ∧
    (feasible (go v (fixed false) (invite true)) ↔ v ≠ privateGoods) ∧
    (AllPrefer (go v (fixed false) (invite true)) first second ↔ v = privateGoods) ∧
    (conflict (go v (fixed false) back) ↔ v ≠ privateGoods) ∧
    (AllPrefer (go v (invite true) (invite true)) second first ↔ v ≠ privateGoods) ∧
    ¬protectedAgreement (go v (fixed false) (invite true)) ∧
    (guarantee v ↔ v = ideal) := by
  cases v <;> simp [go,guarantee,(comparison ..).2,(comparison ..).1,
    (outcomes ..).2.2.1,(outcomes ..).2.2.2.1,(outcomes ..).2.2.2.2,
    select,invite,back,fixed]

theorem clear (v : View) :
    let p := go v (fixed true) (fixed true)
    ∃ r, honors p r ∧ Chooses r ∧ Maximal r [first,second,neither] second := by
  intro p
  have k : ∀ i, p i = ranking := by
    intro i
    cases v <;> cases i <;> rfl
  refine ⟨ranking,⟨?_,?_,?_,?_,?_⟩,
    has_choice ⟨fun _ => Nat.lt_irrefl _,fun _ _ _ i j => Nat.lt_trans j i⟩,by
      simp [Maximal,ranking,scale]⟩
  · intro x y c
    rw [← k false]; exact c false
  all_goals rw [k]; exact id

def firstMirrors (p : B) :=
  (p true second neither → p false second neither) ∧
  (p true neither second → p false neither second)
def secondMirrors (p : B) :=
  (p false first neither → p true first neither) ∧
  (p false neither first → p true neither first)

theorem one_enough {p : B} (h : Ordered p)
    (m : firstMirrors p ∨ secondMirrors p) : feasible p := by
  rcases m with a|a
  · exact ⟨p false,⟨fun _ _ k => k false,id,id,a.2,a.1⟩,has_choice (h false).1⟩
  exact ⟨p true,⟨fun _ _ k => k true,a.2,a.1,id,id⟩,has_choice (h true).1⟩

def detached : B := scored fun i x =>
  if i then (match x with | second => 2 | first => 1 | neither => 0) else earlier false x

theorem neither_needed :
    Ordered detached ∧ personal detached ∧ ¬firstMirrors detached ∧
    ¬secondMirrors detached ∧ feasible detached := by
  have d : Ordered detached := admissible _
  have f : personal detached := by simp [personal,detached,scored,earlier]
  refine ⟨d,f,?_,?_,(boundary d f).mpr ?_⟩ <;>
    simp [firstMirrors,secondMirrors,AllPrefer,detached,scored,earlier]

theorem guarantee_test (allowed : B → Prop) (h : ∀ p, allowed p → Ordered p ∧ personal p) :
    (∀ p, allowed p → feasible p) ↔ ∀ p, allowed p → ¬AllPrefer p first second :=
  ⟨fun k p a => (boundary (h p a).1 (h p a).2).mp (k p a),
    fun k p a => (boundary (h p a).1 (h p a).2).mpr (k p a)⟩

-- Vary who actually adopts the invitation on a restricted family.
theorem adoption (permitted : Bool → Bool → Prop) :
    (∀ x y, permitted x y → feasible (go adopted (invite x) (invite y))) ↔
    ¬ permitted false false := by
  simp [go,(comparison ..).1,select,invite]

-- Encouragement alone need not even alter the ranking of rankings.
theorem weak_offer (v : View) :
    ¬∀ endorse take, feasible (go v (fixed false) ⟨false,endorse,take⟩) := by
  intro h
  have k := h false false
  cases v <;> simp [go,(comparison ..).1,select,fixed] at k

theorem original : ballots false false = readers := by funext i a b; cases i <;> cases a <;> cases b <;> rfl
end Comparison

end Philosophy.Arguments.ParetianLiberal
end
