module

public import Philosophy.Arguments.Mover.Reconstruction

/-!
# Nāgārjuna — The mover moves

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Mover

/-!
## Alternative premises

Do distinct goings require distinct people when a person can exercise several powers?
-/

namespace Alternatives
open Reconstruction
variable {E K A R : Type}

def does (g : E → A) (a : A) (e : E) := a = g e

theorem lost_owners : pairOn path (does (@id Bool)) () ∧
    ¬pairOn path (does (fun _ => ())) () := by
  refine ⟨two_crossings.2.2.1, ?_⟩
  rintro ⟨_,_,a,b,_,_,_,_,_,ne⟩
  exact ne (Subsingleton.elim a b)

def uniform (route : Unit → E → Prop) (kind : E → R) :=
  ∀ e f, route () e → route () f → kind e = kind f

theorem local_boundary (power : E → K) (owner : K → A) (kind : E → R) :
    (∀ r, uniform r kind → independent r () → pairOn r (does (owner ∘ power)) ()) ↔
    (∀ e f, kind e = kind f → owner (power e) = owner (power f) → e = f) := by
  constructor
  · intro h e f same eq
    apply Classical.byContradiction; intro ne
    let r : Unit → E → Prop := fun _ v => v = e ∨ v = f
    have const (v : E) (hv : r () v) : kind v = kind e ∧ owner (power v) = owner (power e) := by
      rcases hv with rfl | rfl
      · exact ⟨rfl,rfl⟩
      · exact ⟨same.symm,eq.symm⟩
    obtain ⟨x,y,a,b,hx,hy,ha,hb,_,diff⟩ := h r
      (fun x y hx hy => (const x hx).1.trans (const y hy).1.symm)
      (doubling.mpr ⟨f,e,.inr rfl,.inl rfl,ne⟩)
    exact diff ((Eq.trans ha (const x hx).2).trans (Eq.trans hb (const y hy).2).symm)
  · intro h r u hi
    obtain ⟨e,f,he,hf,ne⟩ := doubling.mp hi
    exact ⟨e,f,_,_,he,hf,rfl,rfl,ne.symm,fun eq => ne (h f e (u f e hf he) eq.symm)⟩

theorem reused_person :
    let k := @Prod.snd Bool Bool
    let a := @Prod.fst Bool Bool
    (∀ r, uniform r k → independent r () → pairOn r (does a) ()) ∧
    ¬once (does a) ∧ ∃ r, uniform r k ∧ independent r () := by
  refine ⟨(local_boundary id Prod.fst Prod.snd).mpr (fun _ _ k h => Prod.ext h k), ?_, ?_⟩
  · intro h
    have eq := h false (false,true) (false,false) rfl rfl
    contradiction
  · exact ⟨fun _ x => x.2 = true, fun _ _ h k => Eq.trans h k.symm,
      doubling.mpr ⟨(true,true),(false,true),rfl,rfl,by decide⟩⟩

abbrev Act := Bool × Bool × Bool
def samePerson (_ : Unit) (e : Act) := e.1 = false

theorem separate_occasions :
    (∀ r, uniform r (@Prod.snd Bool (Bool × Bool)) →
      independent r () → pairOn r (does Prod.fst) ()) ∧
    ¬(∀ r, uniform r (fun e : Act => e.2.1) →
      independent r () → pairOn r (does Prod.fst) ()) ∧
    samePerson () (false,true,false) ∧ samePerson () (false,false,false) ∧
    samePerson () (false,true,true) := by
  refine ⟨(local_boundary id Prod.fst Prod.snd).mpr (fun _ _ h e => Prod.ext e h),
    ?_,rfl,rfl,rfl⟩
  intro h
  have eq := (local_boundary id Prod.fst (fun e : Act => e.2.1)).mp h
    (false,true,false) (false,true,true) rfl rfl
  contradiction

end Alternatives

/-!
## Boundary case

Could a person be there before walking without already being a mover?
-/

namespace Boundary
open Reconstruction
variable {A E L : Type} (act : A → E → Prop) (place : E → L)

def localActs (l : L) (a : A) (e : E) := act a e ∧ place e = l
def localLimit := ∀ l, once (localActs act place l)

theorem location :
    localLimit act place ↔
      ∀ a e f, act a e → act a f → e ≠ f → place e ≠ place f := by
  constructor
  · intro h a e f he hf n eq
    exact n (h _ a e f ⟨he,eq⟩ ⟨hf,rfl⟩)
  · intro h l a e f he hf
    exact Classical.byContradiction fun n => h a e f he.1 hf.1 n (he.2.trans hf.2.symm)

theorem local_count (h : localLimit act place) (l : L) (r : Unit → E → Prop)
    (full : attended r (localActs act place l)) :
    independent r () ↔ pairOn r (localActs act place l) () :=
  two_agents full (h l) ()

def oneSite (_ : Bool) := ()
def share (a e : Bool) := a = false ∨ e = true

theorem two_places :
    localLimit oneWalker id ∧ ¬localLimit oneWalker oneSite ∧
    independent path () ∧ ¬pairOn path oneWalker () :=
  ⟨fun _ _ _ _ u v => u.2.trans v.2.symm,
    fun h => Bool.noConfusion (h () () false true ⟨trivial,rfl⟩ ⟨trivial,rfl⟩),
    double_without_two.2.1, double_without_two.2.2.2⟩

theorem overlap :
    pairOn path share () ∧ independent share false ∧
    ¬ localLimit share oneSite ∧
    (∀ r : Unit → Bool → Prop, independent r () → pairOn r share ()) := by
  have all : ∀ r : Unit → Bool → Prop, independent r () → pairOn r share () := by
    intro r h
    obtain ⟨e,f,u,v,n⟩ := doubling.mp h
    have yes : r () false ∧ r () true := by cases e <;> cases f <;> simp_all
    exact ⟨false,true,false,true,yes.1,yes.2,Or.inl rfl,Or.inr rfl,by decide,by decide⟩
  exact ⟨all path double_without_two.2.1,
    doubling.mpr ⟨false,true,Or.inl rfl,Or.inl rfl,by decide⟩,
    fun h => Bool.noConfusion (h () false false true ⟨Or.inl rfl,rfl⟩ ⟨Or.inl rfl,rfl⟩),all⟩

theorem distinct :
    localLimit separateWalkers oneSite ∧
    pairOn path (localActs separateWalkers oneSite ()) () ∧
    ¬ independent separateWalkers false := by
  have h : once separateWalkers := fun a e f u v => Eq.trans (Eq.symm u) v
  have lim : localLimit separateWalkers oneSite := fun _ a e f u v => h a e f u.1 v.1
  have full : attended path (localActs separateWalkers oneSite ()) :=
    fun _ e _ => ⟨e,rfl,rfl⟩
  exact ⟨lim,(local_count _ _ lim _ path full).mp double_without_two.2.1,
    (exact_obstruction _).mpr h false⟩
inductive Item where | person | walker | walk
open Item
def logbook (now : Bool) (_ : Unit) (today : Bool) := today = false ∨ now = true
def present (now : Bool) (i : Unit) (today : Bool) := logbook now i today ∧ today = true
def obtains (now : Bool) : Item → Prop
  | person => True
  | walker => designated (present now) ()
  | walk => now = true

theorem role (now : Bool) :
    (obtains now walker ↔ obtains now walk) ∧ walker ≠ walk := by
  refine ⟨⟨?_, fun h => ⟨true,Or.inr h,rfl⟩⟩, by intro h; cases h⟩
  rintro ⟨e,h,rfl⟩
  exact h.resolve_left (by decide)

theorem priority :
    obtains false person ∧ designated (logbook false) () ∧
    ¬ obtains false walker ∧ obtains true walker ∧
    ordinary (present true) () ∧ ¬ independent (present true) () ∧
    independent (logbook true) () := by
  have unit : once (present true) := fun _ _ _ h k => h.2.trans k.2.symm
  exact ⟨trivial,⟨false,Or.inl rfl⟩,fun h => Bool.noConfusion ((role false).1.mp h),
    (role true).1.mpr rfl, reuse.mpr ((role true).1.mpr rfl),
    (exact_obstruction _).mpr unit (), doubling.mpr ⟨false,true, Or.inl rfl, Or.inr rfl,by decide⟩⟩
end Boundary

/-!
## Related arguments

Does the doubling of going apply to sight when sight is a means used by a seer?
-/

namespace Exchange

open Reconstruction
variable {E A X : Type}

def Count (R : A → E → Prop) := ∀ route : Unit → E → Prop,
  attended route R → independent route () → pairOn route R ()

def Unique (R : A → E → Prop) := ∀ e a b, R a e → R b e → a = b

-- MMK II. Freeze the role of the limit on like performances.
theorem mover {R : A → E → Prop} (u : Unique R) (c : Count R) :
    (∀ a, ¬ independent R a) ∧ (∀ a, designated R a → ordinary R a) :=
  ⟨(exact_obstruction R).mpr ((counting_exact u).mp c),fun _ => reuse.mpr⟩

theorem no_limit : Unique oneWalker ∧ independent oneWalker () ∧ ¬ Count oneWalker :=
  ⟨fun _ _ _ _ _ => Subsingleton.elim .., double_without_two.2.2.1,
    fun c => double_without_two.2.2.2 (c path double_without_two.1 double_without_two.2.1)⟩

-- Residual evidence for the name when the predicated act is withheld.
def apart (R : A → E → Prop) (a : A) (name : (E → Prop) → Prop) :=
  ∃ e, R a e ∧ name (fun f => R a f ∧ f ≠ e)
def active (s : E → Prop) := ∃ f, s f

theorem strict (R : A → E → Prop) (a : A) :
    apart R a active ↔ independent R a := by
  rw [doubling]
  constructor
  · rintro ⟨e,h,f,k,ne⟩
    exact ⟨e,f,h,k,ne⟩
  rintro ⟨e,f,h,k,ne⟩
  exact ⟨e,h,f,k,ne⟩

-- III. An eye may be designated via an object of sight.
def byObject (shows : E → X → Prop) (s : E → Prop) := ∃ x f, s f ∧ shows f x

theorem sight (R : A → E → Prop) (a : A) (shows : E → X → Prop) :
    apart R a (byObject shows) → independent R a := by
  rintro ⟨e,h,_,f,⟨k,ne⟩,_⟩
  exact doubling.mpr ⟨e,f,h,k,ne⟩

theorem analogy {R : A → E → Prop} (u : Unique R) (c : Count R)
    (a : A) (shows : E → X → Prop) : ¬ apart R a (byObject shows) :=
  fun h => (mover u c).1 a (sight R a shows h)

-- Changing the unit of deletion to an object of sight.
def seen (R : A → E → Prop) (shows : E → X → Prop) (a : A) (x : X) :=
  ∃ e, R a e ∧ shows e x

theorem objects {R : A → E → Prop} {shows : E → X → Prop}
    (unit : once shows) (a : A) :
    independent (seen R shows) a → independent R a := by
  intro h
  obtain ⟨x,y,⟨e,he,hx⟩,⟨f,hf,hy⟩,ne⟩ := doubling.mp h
  refine doubling.mpr ⟨e,f,he,hf,?_⟩
  rintro rfl
  exact ne (unit _ _ _ hy hx)

def field (_ : Bool) (_ : Bool) := True

theorem panorama :
    Unique single ∧ Count single ∧ ordinary single () ∧
    independent (seen single field) () ∧ ¬ apart single () (byObject field) := by
  have u : Unique single := fun _ _ _ _ _ => Subsingleton.elim ..
  have c := (counting_exact u).mpr one_step.1
  exact ⟨u,c,one_step.2.1,doubling.mpr ⟨true,false,⟨true,rfl,trivial⟩,
    ⟨true,rfl,trivial⟩,by decide⟩,analogy u c () field⟩

-- III.5cd. The agent can employ different means on different acts.
variable {I : Type}
def Equipped (R : A → E → Prop) (uses : I → E → Prop) :=
  ∀ a e, R a e → ∃ i, uses i e
def Common (R : A → E → Prop) (uses : I → E → Prop) :=
  ∀ a e f, R a e → R a f → ∃ i, uses i e ∧ uses i f

theorem shared_means {R : A → E → Prop} {uses : I → E → Prop}
    (same : Common R uses) (a : A) (h : apart R a active) :
    ∃ i, independent uses i := by
  obtain ⟨e,f,he,hf,ne⟩ := doubling.mp ((strict R a).mp h)
  obtain ⟨i,hi,ki⟩ := same a e f he hf
  exact ⟨i,doubling.mpr ⟨e,f,hi,ki,ne⟩⟩

theorem back_to_agent {R : A → E → Prop} {uses : I → E → Prop}
    (u : Unique uses) (c : Count uses) (eqp : Equipped R uses) :
    (∀ a, ¬ apart R a active) ↔ Common R uses := by
  constructor
  · intro ban a e f he hf
    have ef : f = e := by
      apply Classical.byContradiction
      intro ne
      exact ban a ⟨e,he,f,hf,ne⟩
    subst f
    obtain ⟨i,h⟩ := eqp a e he
    exact ⟨i,h,h⟩
  intro same a h
  obtain ⟨i,hi⟩ := shared_means same a h
  exact (mover u c).1 i hi

theorem changed_means :
    Unique separateWalkers ∧ Count separateWalkers ∧ Equipped oneWalker separateWalkers ∧
    (∀ i, ¬ independent separateWalkers i) ∧
    apart oneWalker () active ∧ ¬ Common oneWalker separateWalkers := by
  have u : Unique separateWalkers := fun _ _ _ h k => h.trans k.symm
  have c := (counting_exact u).mpr two_crossings.2.1
  have eqp : Equipped oneWalker separateWalkers := fun _ e _ => ⟨e,rfl⟩
  have yes := (strict oneWalker ()).mpr no_limit.2.1
  exact ⟨u,c,eqp,(mover u c).1,yes,fun h => (back_to_agent u c eqp).mpr h () yes⟩

-- A designation can rest on something outside the present record.
theorem residue {R : A → E → Prop} (u : Unique R) (c : Count R) (a : A)
    (label : (E → Prop) → Prop) :
    apart R a label ↔ designated R a ∧ label (fun _ => False) := by
  have empty (e) (he : R a e) : (fun f => R a f ∧ f ≠ e) = (fun _ => False) := by
    funext f
    exact propext ⟨fun h => h.2 ((counting_exact u).mp c a f e h.1 he), False.elim⟩
  constructor
  · rintro ⟨e,he,h⟩
    rw [empty e he] at h
    exact ⟨⟨e,he⟩,h⟩
  rintro ⟨⟨e,he⟩,h⟩
  exact ⟨e,he,by rw [empty e he]; exact h⟩

def trained (past : Prop) (s : E → Prop) := past ∨ active s

def lens (i e : Bool) := i = false ∧ e = true

theorem one_scene :
    Common single lens ∧ Unique lens ∧ Count lens ∧ ordinary lens false ∧
    ordinary single () ∧ ¬ apart single () active ∧
    ∀ past : Prop, apart single () (trained past) ↔ past := by
  have u : Unique lens := fun _ _ _ h k => h.1.trans k.1.symm
  have c := (counting_exact u).mpr (fun _ _ _ h k => h.2.trans k.2.symm)
  have same : Common single lens := fun _ _ _ h k => ⟨false,⟨rfl,h⟩,⟨rfl,k⟩⟩
  have eqp : Equipped single lens := fun _ _ h => ⟨false,rfl,h⟩
  refine ⟨same,u,c,reuse.mpr ⟨true,rfl,rfl⟩,one_step.2.1,
    (back_to_agent u c eqp).mpr same (),?_⟩
  intro past
  rw [residue panorama.1 panorama.2.1]
  simp [trained,active,reuse.mp one_step.2.1]

-- For an existential predication even a single presented object suffices.
theorem object_needed (R : A → E → Prop) (a : A) (shows : E → X → Prop) :
    apart R a (byObject shows) ↔ independent R a ∧ designated (seen R shows) a := by
  constructor
  · intro h
    refine ⟨sight R a shows h,?_⟩
    obtain ⟨_,_,x,f,⟨hf,_⟩,hx⟩ := h
    exact ⟨x,f,hf,hx⟩
  rintro ⟨h,x,f,hf,hx⟩
  obtain ⟨j,k,hj,hk,ne⟩ := doubling.mp h
  by_cases eq : f = j
  · subst f
    exact ⟨k,hk,x,j,⟨hj,Ne.symm ne⟩,hx⟩
  exact ⟨j,hj,x,f,⟨hf,eq⟩,hx⟩

theorem loss (shows : Bool → X → Prop) :
    apart oneWalker () (byObject shows) ↔ ∃ e x, shows e x := by
  rw [object_needed]
  constructor
  · rintro ⟨_,x,e,_,h⟩
    exact ⟨e,x,h⟩
  rintro ⟨e,x,h⟩
  exact ⟨no_limit.2.1,x,e,trivial,h⟩

theorem partial_presentation :
    independent oneWalker () ∧
    ¬ apart oneWalker () (byObject (fun (_ : Bool) (_ : Unit) => False)) ∧
    apart oneWalker () (byObject (fun e (_ : Unit) => e = true)) ∧
    ¬ byObject (fun e (_ : Unit) => e = true) (fun f => oneWalker () f ∧ f ≠ true) := by
  refine ⟨no_limit.2.1,?_,(loss _).mpr ⟨true,(),rfl⟩,?_⟩
  · intro h
    obtain ⟨_,_,bad⟩ := (loss _).mp h
    exact bad
  rintro ⟨_,_,⟨_,ne⟩,eq⟩
  exact ne eq

end Exchange

end Philosophy.Arguments.Mover
end
