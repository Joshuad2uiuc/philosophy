module

public import Philosophy.Arguments.AnomalousMonism.Reconstruction

/-!
# Davidson — Anomalous monism

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.AnomalousMonism

/-!
## Alternative premises

Does one physical cause per physical effect suffice to physically describe every interacting
mental token?
-/

namespace Alternatives
open Reconstruction Reconstruction.Idiom
variable {E D : Type}
def weak (s : Model E D) :=
  ∀ x y, s.Physical y → s.causes x y → ∃ z, s.Physical z ∧ s.causes z y
def only (s : Model E D) :=
  ∀ x z y, s.causes x y → s.causes z y → x = z
def strong (s : Model E D) :=
  ∀ x y, s.Physical y → s.causes x y → s.Physical x

theorem repair (s : Model E D) (w : weak s) (u : only s) : strong s := by
  intro x y py edge
  obtain ⟨z,pz,zy⟩ := w x y py edge
  exact (u x z y edge zy).symm ▸ pz

abbrev Token := Fin 3
def test (edge : Token → Token → Prop) : Model Token (Token × Bool) where
  causes := edge
  fits d x := x = d.1
  language d := if d.1 = 0 then (if d.2 then mental else other) else physical
  candidate d e := d.2 = false ∧ e.2 = false ∧ edge d.1 e.1

theorem physical_iff (edge : Token → Token → Prop) (x : Token) :
    (test edge).Physical x ↔ x ≠ 0 := by
  constructor
  · rintro ⟨⟨i,b⟩,lang,fit,_⟩
    change x = i at fit
    subst i
    intro bad
    subst x
    cases b <;> cases lang
  · intro h
    exact ⟨(x,false), by simp [test,h], rfl, fun _ e => e⟩

theorem laws (edge : Token → Token → Prop) :
    (test edge).Nomological ∧ (test edge).Anomalism ∧ (test edge).Individuates ∧
    (test edge).Mental 0 ∧ ¬ ∃ x, (test edge).Mental x ∧ (test edge).Physical x := by
  refine ⟨?_, ?_, ?_, ⟨(0,true),rfl,rfl,fun _ e => e⟩, ?_⟩
  · intro x y h
    exact ⟨(x,false),(y,false),⟨⟨rfl,rfl,h⟩, fun z hz =>
      ⟨y, (show z = x from hz).symm ▸ h, rfl⟩⟩, rfl, rfl⟩
  · rintro ⟨x,b⟩ ⟨y,c⟩ ⟨⟨hb,hc,_⟩,_⟩
    simp at hb hc
    simp [test,hb,hc]
    split <;> split <;> simp
  · exact fun d x lang fit => ⟨d,lang,fit,fun y hy =>
      (show y = d.1 from hy).trans (Eq.symm fit)⟩
  · rintro ⟨x, ⟨d,lang,fit,_⟩,phys⟩
    have h : d.1 ≠ 0 := (show x = d.1 from fit) ▸ (physical_iff _ x).mp phys
    simp [test,h] at lang

def parallel (x y : Token) := (x = 0 ∨ x = 1) ∧ y = 2
def reverse (x y : Token) := x = 1 ∧ (y = 0 ∨ y = 2)

theorem two_causes :
    (test parallel).Interaction ∧ weak (test parallel) ∧
    ¬ strong (test parallel) ∧ ¬ only (test parallel) :=
  ⟨⟨0,(laws _).2.2.2.1,2,(physical_iff _ _).mpr (by decide),Or.inl ⟨Or.inl rfl,rfl⟩⟩,
    fun _ _ _ h => ⟨1,(physical_iff _ _).mpr (by decide),Or.inr rfl,h.2⟩,
    fun s => (physical_iff _ 0).mp (s 0 2 ((physical_iff _ _).mpr (by decide))
      ⟨Or.inl rfl,rfl⟩) rfl, fun u => (by decide : (0 : Token) ≠ 1)
      (u 0 1 2 ⟨Or.inl rfl,rfl⟩ ⟨Or.inr rfl,rfl⟩)⟩

theorem reversed :
    (test reverse).Interaction ∧ weak (test reverse) ∧ only (test reverse) ∧
    strong (test reverse) ∧ (test reverse).causes 1 2 ∧ (test reverse).Physical 2 := by
  have st : strong (test reverse) :=
    fun x _ _ h => (physical_iff _ x).mpr (by rw [show x = 1 from h.1]; decide)
  exact ⟨⟨0,(laws _).2.2.2.1,1,(physical_iff _ _).mpr (by decide),Or.inr ⟨rfl,Or.inl rfl⟩⟩,
    fun x y py h => ⟨x,st x y py h,h⟩, fun _ _ _ h k => h.1.trans k.1.symm,
    st, ⟨rfl,Or.inr rfl⟩, (physical_iff _ _).mpr (by decide)⟩

end Alternatives

/-!
## Boundary case

When do physical time stamps identify the decisions covered by a law?
-/

namespace Boundary
open Reconstruction

open Idiom
abbrev Index := Fin 3
inductive Token where
  | decideOn (i : Index)
  | move (i : Index)
inductive Term where
  | intention (i : Index)
  | action (i : Index)
  | activation | contraction
  | clock (t : Nat)
  | timedActivation (t : Nat)
open Token Term

def describes (time : Index → Nat) (join : Bool) : Term → Token → Prop
  | intention i, x => x = decideOn i
  | action i, x => x = move i
  | activation, x => ∃ i, x = decideOn i
  | contraction, x => ∃ i, x = move i
  | clock t, decideOn i | clock t, move i => time i = t
  | timedActivation t, x => join = true ∧ ∃ i, x = decideOn i ∧ time i = t

def code (physicalClass : Bool) : Term → Idiom
  | intention _ => mental
  | activation | timedActivation _ => if physicalClass then physical else other
  | _ => physical

def lab (time : Index → Nat) (join pc : Bool) : Model Token Term where
  causes x y := ∃ i, x = decideOn i ∧ y = move i
  fits := describes time join
  language := code pc
  candidate d e := d = activation ∧ e = contraction

variable (time : Index → Nat) (join pc : Bool)

theorem participates (i : Index) :
    (lab time join pc).Mental (decideOn i) ∧ (lab time join pc).Interacts (decideOn i) :=
  ⟨⟨intention i,rfl,rfl,fun _ h => h⟩,move i,
    ⟨action i,rfl,rfl,fun _ h => h⟩,.inl ⟨i,rfl,rfl⟩⟩

theorem principles :
    (lab time join pc).Interaction ∧ (lab time join pc).Nomological ∧
    (lab time join pc).Anomalism ∧ (lab time join true).LawLanguages := by
  refine ⟨⟨_, participates time join pc 0⟩,?_,?_,?_⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    refine ⟨activation,contraction,⟨⟨rfl,rfl⟩,?_⟩,⟨i,rfl⟩,⟨i,rfl⟩⟩
    rintro _ ⟨j,rfl⟩
    exact ⟨move j,⟨j,rfl,rfl⟩,⟨j,rfl⟩⟩
  · rintro _ _ ⟨⟨rfl,rfl⟩,_⟩
    cases pc <;> simp [lab,code]
  · rintro _ _ ⟨⟨rfl,rfl⟩,_⟩
    exact ⟨.inr rfl,.inr rfl⟩

theorem unique_time (i : Index) :
    (lab time join pc).Physical (decideOn i) ↔
    pc = true ∧ join = true ∧ ∀ j, time j = time i → j = i := by
  constructor
  · rintro ⟨d,lang,fit,unique⟩
    change code pc d = physical at lang
    change describes time join d _ at fit
    cases d with
    | intention => cases lang
    | action | contraction => simp [describes] at fit
    | clock t => cases unique (move i) fit
    | activation =>
      have a := unique (decideOn 0) ⟨0,rfl⟩
      have b := unique (decideOn 1) ⟨1,rfl⟩
      exact False.elim ((by decide : (0 : Index) ≠ 1) (Token.decideOn.inj (a.trans b.symm)))
    | timedActivation t =>
      obtain ⟨enabled,j,eq,stamp⟩ := fit
      cases eq
      refine ⟨(by cases pc <;> first | rfl | cases lang), enabled, ?_⟩
      intro k same
      exact Token.decideOn.inj (unique _ ⟨enabled,k,rfl,same.trans stamp⟩)
  · rintro ⟨rfl,rfl,ident⟩
    refine ⟨timedActivation (time i),rfl,⟨rfl,i,rfl,rfl⟩,?_⟩
    rintro _ ⟨_,j,rfl,t⟩
    exact congrArg decideOn (ident j t)

theorem full (distinct : Function.Injective time) :
    (lab time true true).Individuates ∧
    (∀ i, (lab time true true).Physical (decideOn i)) ∧
    ∃ x, (lab time true true).Mental x ∧ (lab time true true).Physical x := by
  have ph : ∀ i, (lab time true true).Physical (decideOn i) :=
    fun i => (unique_time time _ _ i).mpr ⟨rfl,rfl,fun _ h => distinct h⟩
  have names : (lab time true true).Individuates := by
    intro _ x _ _
    cases x with
    | decideOn i => exact ph i
    | move i => exact ⟨action i,rfl,rfl,fun _ h => h⟩
  obtain ⟨a,b,c,d⟩ := principles time true true
  exact ⟨names,ph,(lab time true true).token_identity a b c d names⟩

theorem marker_only :
    (∀ i, (lab Fin.val false true).fits activation (decideOn i) ∧
      (lab Fin.val false true).fits (clock i.val) (move i) ∧
      (∀ j, (lab Fin.val false true).fits (clock i.val) (decideOn j) ↔ j = i)) ∧
    (∀ i, ¬ (lab Fin.val false true).Physical (decideOn i)) ∧
    (∀ i, ¬ (lab Fin.val true false).Physical (decideOn i)) ∧
    (∀ i, (lab Fin.val true true).Physical (decideOn i)) :=
  ⟨fun i => ⟨⟨i,rfl⟩,rfl,fun _ => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩⟩,
    fun i h => Bool.noConfusion ((unique_time _ _ _ i).mp h).2.1,
    fun i h => Bool.noConfusion ((unique_time _ _ _ i).mp h).1,
    (full _ (fun _ _ h => Fin.ext h)).2.1⟩

def shared (i : Index) := if i = 0 then 0 else 1

theorem mixed :
    (∃ x, (lab shared true true).Mental x ∧ (lab shared true true).Physical x) ∧
    ((lab shared true true).Interacts (decideOn 1) ∧
      (lab shared true true).Mental (decideOn 1) ∧
      ¬ (lab shared true true).Physical (decideOn 1)) ∧
    ¬ (lab shared true true).Physical (decideOn 2) ∧
    ¬ (lab shared true true).Individuates := by
  have named : (lab shared true true).Physical (decideOn 0) := by
    apply (unique_time _ _ _ _).mpr
    refine ⟨rfl,rfl,?_⟩
    intro j h; unfold shared at h; split at h <;> simp_all
  have fail : ¬ (lab shared true true).Physical (decideOn 1) :=
    fun h => (by decide : (2 : Index) ≠ 1) (((unique_time _ _ _ _).mp h).2.2 2 rfl)
  have yes := participates shared true true 1
  exact ⟨⟨_,(participates _ _ _ 0).1,named⟩,⟨yes.2,yes.1,fail⟩,
    fun h => (by decide : (1 : Index) ≠ 2) (((unique_time _ _ _ _).mp h).2.2 1 rfl),
    fun h => fail (h activation _ rfl ⟨1,rfl⟩)⟩

inductive Built (t : Index → Nat) : (Token → Prop) → Prop where
  | atom (d : Term) (lang : code true d = physical) : Built t (describes t true d)
  | and {p q} : Built t p → Built t q → Built t (fun x => p x ∧ q x)
  | not {p} : Built t p → Built t (fun x => ¬ p x)

theorem tied {i j : Index} (eq : time i = time j) (p : Token → Prop)
    (formed : Built time p) : p (decideOn i) ↔ p (decideOn j) := by
  induction formed with
  | atom d lang => cases d <;> simp [code,describes,eq] at lang ⊢
  | and _ _ ih ig => exact and_congr ih ig
  | not _ ih => exact not_congr ih

def causeOf (i : Index) (x : Token) : Prop :=
  ∃ y, (lab shared true true).causes x y ∧ (lab shared true true).fits (action i) y

theorem relational (i : Index) (x : Token) : causeOf i x ↔ x = decideOn i := by
  constructor
  · rintro ⟨_,⟨k,rfl,rfl⟩,fit⟩
    exact congrArg decideOn (Token.move.inj fit)
  · rintro rfl
    exact ⟨move i,⟨i,rfl,rfl⟩,rfl⟩

theorem extra_language : ¬ Built shared (causeOf 1) := by
  intro h
  have m := (tied shared (i := 1) (j := 2) rfl _ h).mp ((relational _ _).mpr rfl)
  exact (by decide : (2 : Index) ≠ 1) (Token.decideOn.inj ((relational _ _).mp m))
end Boundary

/-!
## Related arguments

Can unique causal positions supply the individual physical descriptions needed for Davidson’s
identity argument?
-/

namespace Exchange
open Reconstruction (Model Idiom)

open Reconstruction.Idiom
inductive Event where
  | pulse (i : Bool)
  | decision (i : Bool)
  | motion
open Event

def cause : Event → Event → Prop
  | pulse i, decision j => i = j
  | decision _, motion => True
  | _,_ => False

def SameLinks (x y : Event) :=
  (∀ u, cause u x ↔ cause u y) ∧ (∀ v, cause x v ↔ cause y v)

theorem distinct (x y : Event) (h : SameLinks x y) : x = y := by
  cases x with
  | pulse i =>
    have e := (h.2 (decision i)).mp rfl
    cases y <;> simp_all [cause]
  | decision i =>
    have e := (h.1 (pulse i)).mp rfl
    cases y <;> simp_all [cause]
  | motion =>
    have e := (h.1 (decision true)).mp trivial
    cases y <;> simp_all [cause]

inductive Formula where
  | signal | activation | move | mark
  | neg (p : Formula)
  | both (p q : Formula)
  | fromCause (p : Formula)
  | toEffect (p : Formula)
open Formula

def truth (anchor : Bool) : Formula → Event → Prop
  | signal,x => ∃ i, x = pulse i
  | activation,x => ∃ i, x = decision i
  | move,x => x = motion
  | mark,x => anchor = true ∧ x = pulse true
  | neg p,x => ¬truth anchor p x
  | both p q,x => truth anchor p x ∧ truth anchor q x
  | fromCause p,x => ∃ y, cause y x ∧ truth anchor p y
  | toEffect p,x => ∃ y, cause x y ∧ truth anchor p y

inductive Word where
  | publicF (p : Formula)
  | intention (i : Bool)
open Word

def model (anchor : Bool) : Model Event Word where
  causes := cause
  language
    | publicF _ => physical
    | intention _ => mental
  fits
    | publicF p,x => truth anchor p x
    | intention i,x => x = decision i
  candidate d e :=
    (d = publicF signal ∧ e = publicF activation) ∨
    (d = publicF activation ∧ e = publicF move)

theorem cases_law (k : Bool) :
    (model k).Interaction ∧ (model k).Nomological ∧ (model k).Anomalism ∧
    (model k).LawLanguages ∧
    ∀ i, (model k).Mental (decision i) ∧ (model k).Interacts (decision i) := by
  have j (i : Bool) :
      (model k).Mental (decision i) ∧ (model k).Interacts (decision i) :=
    ⟨⟨intention i,rfl,rfl,fun _ h => h⟩,
      motion,⟨publicF move,rfl,rfl,fun _ h => h⟩,Or.inl trivial⟩
  have first : (model k).Strict (publicF signal) (publicF activation) := by
    refine ⟨Or.inl ⟨rfl,rfl⟩,?_⟩
    intro x h
    change ∃ i, x = pulse i at h
    obtain ⟨i,rfl⟩ := h
    exact ⟨decision i,rfl,i,rfl⟩
  have second : (model k).Strict (publicF activation) (publicF move) := by
    refine ⟨Or.inr ⟨rfl,rfl⟩,?_⟩
    intro x h
    change ∃ i, x = decision i at h
    obtain ⟨i,rfl⟩ := h
    exact ⟨motion,trivial,rfl⟩
  refine ⟨⟨_,j true⟩,?_,?_,?_,j⟩
  · intro x y h
    change cause x y at h
    cases x <;> cases y <;> simp only [cause] at h <;> try contradiction
    · exact ⟨_,_,first,⟨_,rfl⟩,_,rfl⟩
    exact ⟨_,_,second,⟨_,rfl⟩,rfl⟩
  · rintro d e ⟨h,_⟩
    change (d = publicF signal ∧ e = publicF activation) ∨
      (d = publicF activation ∧ e = publicF move) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [model]
  rintro d e ⟨h,_⟩
  change (d = publicF signal ∧ e = publicF activation) ∨
    (d = publicF activation ∧ e = publicF move) at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [model]

def flip : Event → Event
  | pulse i => pulse (!i)
  | decision i => decision (!i)
  | motion => motion

theorem twice (x : Event) : flip (flip x) = x := by cases x <;> simp [flip]
theorem symmetric (x y : Event) : cause (flip x) (flip y) ↔ cause x y := by
  cases x <;> cases y <;> simp [cause,flip]

theorem invariant (p : Formula) (x : Event) :
    truth false p x ↔ truth false p (flip x) := by
  induction p generalizing x with
  | signal | activation | move | mark => cases x <;> simp [flip,truth]
  | neg _ ih => exact not_congr (ih x)
  | both _ _ ih jh => exact and_congr (ih x) (jh x)
  | fromCause _ ih =>
    rw [truth,truth]
    constructor
    · rintro ⟨u,c,t⟩; exact ⟨flip u,(symmetric _ _).mpr c,(ih u).mp t⟩
    rintro ⟨u,c,t⟩
    exact ⟨flip u,by simpa only [twice] using (symmetric _ _).mpr c,(ih u).mp t⟩
  | toEffect _ ih =>
    rw [truth,truth]
    constructor
    · rintro ⟨u,c,t⟩; exact ⟨flip u,(symmetric _ _).mpr c,(ih u).mp t⟩
    rintro ⟨u,c,t⟩
    exact ⟨flip u,by simpa only [twice] using (symmetric _ _).mpr c,(ih u).mp t⟩

theorem obstruction :
    ¬(model false).Individuates ∧
    ¬∃ x, (model false).Mental x ∧ (model false).Physical x := by
  have no : ¬∃ x, (model false).Mental x ∧ (model false).Physical x := by
    rintro ⟨x,⟨d,l,h,_⟩,p,k,f,u⟩
    cases d with
    | publicF _ => contradiction
    | intention i =>
      change x = decision i at h
      subst x
      cases p with
      | intention _ => contradiction
      | publicF z =>
        have bad := u _ ((invariant z _).mp f)
        cases i <;> simp [flip] at bad
  refine ⟨fun refineAll => no ?_,no⟩
  obtain ⟨j,n,a,l,_⟩ := cases_law false
  exact (model false).token_identity j n a l refineAll

def names : Event → Formula
  | motion => move
  | pulse true => mark
  | pulse false => both signal (neg mark)
  | decision i => fromCause (if i then mark else both signal (neg mark))

theorem anchor (x y : Event) : truth true (names x) y ↔ y = x := by
  have casesE (p : Event → Prop) :
      (∃ z, p z) ↔ p (pulse true) ∨ p (pulse false) ∨ p (decision true) ∨
        p (decision false) ∨ p motion := by
    constructor
    · rintro ⟨z,h⟩
      cases z with
      | motion => exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      | pulse i => cases i <;> simp [h]
      | decision i => cases i <;> simp [h]
    rintro (h|h|h|h|h) <;> exact ⟨_,h⟩
  cases x <;> try cases ‹Bool›
  all_goals cases y <;> simp [truth,casesE,names,cause]
  all_goals cases ‹Bool› <;> simp

theorem repaired :
    (model true).Individuates ∧
    (∃ x, (model true).Mental x ∧ (model true).Physical x) ∧
    ∀ i, (model true).Physical (decision i) := by
  have yes (x : Event) : (model true).Physical x :=
    ⟨publicF (names x),rfl,(anchor x x).mpr rfl,fun y => (anchor x y).mp⟩
  have all : (model true).Individuates := fun _ x _ _ => yes x
  obtain ⟨j,n,a,l,_⟩ := cases_law true
  exact ⟨all,(model true).token_identity j n a l all,fun _ => yes _⟩

inductive Node (I : Type) where
  | edge (i : I)
  | act (i : I)
  | common
open Node
variable {I K : Type}

def arrow : Node I → Node I → Prop
  | edge i, act j => i = j
  | act _, common => True
  | _,_ => False

def result (p : Node I → Prop) : Node I → Prop
  | edge i => p (act i)
  | act _ => p common
  | common => False

def origin (p : Node I → Prop) : Node I → Prop
  | edge _ => False
  | act i => p (edge i)
  | common => ∃ i, p (act i)

theorem transitions (p : Node I → Prop) (x : Node I) :
    (result p x ↔ ∃ y, arrow x y ∧ p y) ∧
    (origin p x ↔ ∃ y, arrow y x ∧ p y) := by
  have elim (q : Node I → Prop) :
      (∃ y, q y) ↔ (∃ i, q (edge i)) ∨ (∃ i, q (act i)) ∨ q common := by
    constructor
    · rintro ⟨y,h⟩
      cases y
      · exact Or.inl ⟨_,h⟩
      · exact Or.inr (Or.inl ⟨_,h⟩)
      exact Or.inr (Or.inr h)
    rintro (⟨_,h⟩|⟨_,h⟩|h) <;> exact ⟨_,h⟩
  cases x <;> simp [elim,origin,result,arrow]

-- Reversing causation switches origin and result.
inductive Public (tag : I → K) (rev : Bool) : (Node I → Prop) → Prop where
  | branch (k : K) : Public tag rev (fun x => ∃ i, x = edge i ∧ tag i = k)
  | action : Public tag rev (fun x => ∃ i, x = act i)
  | center : Public tag rev (fun x => x = common)
  | negative {p} : Public tag rev p → Public tag rev (fun x => ¬p x)
  | andP {p q} : Public tag rev p → Public tag rev q → Public tag rev (fun x => p x ∧ q x)
  | incoming {p} : Public tag rev p → Public tag rev (if rev then result p else origin p)
  | outgoing {p} : Public tag rev p → Public tag rev (if rev then origin p else result p)

theorem together (tag : I → K) (rev : Bool) {p : Node I → Prop}
    (built : Public tag rev p) (i j : I) (eq : tag i = tag j) :
    (p (edge i) ↔ p (edge j)) ∧ (p (act i) ↔ p (act j)) := by
  induction built with
  | branch k => simp [eq]
  | action | center => simp
  | negative _ ih => exact ⟨not_congr ih.1,not_congr ih.2⟩
  | andP _ _ l r => exact ⟨and_congr l.1 r.1,and_congr l.2 r.2⟩
  | incoming _ ih | outgoing _ ih => cases rev <;> simp [result,origin,ih.1,ih.2]

def named (tag : I → K) (rev : Bool) (i : I) :=
  ∃ p, Public tag rev p ∧ ∀ x, p x ↔ x = act i

theorem characterization (tag : I → K) (rev : Bool) (i : I) :
    named tag rev i ↔ ∀ j, tag j = tag i → j = i := by
  constructor
  · rintro ⟨p,b,h⟩ j e
    exact Node.act.inj ((h _).mp ((together tag rev b j i e).2.mpr ((h _).mpr rfl)))
  intro unique
  let p : Node I → Prop := fun x => ∃ j, x = edge j ∧ tag j = tag i
  have b : Public tag rev p := .branch _
  refine ⟨origin p,?_,?_⟩
  · cases rev
    · exact Public.incoming b
    exact Public.outgoing b
  intro x
  cases x with
  | edge _ | common => simp [origin,p]
  | act j =>
    simp [origin,p]
    exact ⟨unique j,fun e => congrArg tag e⟩

def oneMark (i : Fin 3) := decide (i = 0)
theorem third (rev : Bool) :
    named oneMark rev 0 ∧ ¬named oneMark rev 1 ∧ ¬named oneMark rev 2 ∧
    (∀ i : Fin 3, named id rev i) := by
  simp only [characterization]
  exact ⟨by decide,fun h => (by decide : (2 : Fin 3) ≠ 1) (h 2 rfl),
    fun h => (by decide : (1 : Fin 3) ≠ 2) (h 1 rfl),fun _ _ e => e⟩

theorem event_cases (p : Event → Prop) :
    (∃ z, p z) ↔ p (pulse true) ∨ p (pulse false) ∨ p (decision true) ∨
      p (decision false) ∨ p motion := by
  constructor
  · rintro ⟨z,h⟩
    cases z with
    | motion => exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    | pulse i => cases i <;> simp [h]
    | decision i => cases i <;> simp [h]
  rintro (h|h|h|h|h) <;> exact ⟨_,h⟩

def extra (k : Bool) (x y : Event) :=
  cause x y ∨ (k = true ∧ x = pulse true ∧ y = decision false)
def multiple (k : Bool) (x : Event) :=
  ∃ y z, extra k x y ∧ extra k x z ∧ y ≠ z

theorem number (k : Bool) (x : Event) :
    multiple k x ↔ k = true ∧ x = pulse true := by
  cases k <;> cases x <;> try cases ‹Bool›
  all_goals simp [multiple,event_cases,extra,cause]

def richerTruth (k permit : Bool) : Formula → Event → Prop
  | mark,x => permit = true ∧ multiple k x
  | neg p,x => ¬richerTruth k permit p x
  | both p q,x => richerTruth k permit p x ∧ richerTruth k permit q x
  | fromCause p,x => ∃ y, extra k y x ∧ richerTruth k permit p y
  | toEffect p,x => ∃ y, extra k x y ∧ richerTruth k permit p y
  | p,x => truth false p x

def revision (k permit : Bool) : Model Event Word :=
  { model false with
    causes := extra k
    fits := fun d x => match d with
      | publicF p => richerTruth k permit p x
      | intention i => x = decision i }

theorem still_tied (k permit : Bool) (missing : ¬(k = true ∧ permit = true)) (p : Formula) :
    (richerTruth k permit p (pulse true) ↔ richerTruth k permit p (pulse false)) ∧
    (richerTruth k permit p (decision true) ↔ richerTruth k permit p (decision false)) := by
  induction p with
  | signal | activation | move => simp [richerTruth,truth]
  | mark => simp [richerTruth,number, and_comm,missing]
  | neg _ h => exact ⟨not_congr h.1,not_congr h.2⟩
  | both _ _ a b => exact ⟨and_congr a.1 b.1,and_congr a.2 b.2⟩
  | fromCause _ h | toEffect _ h =>
    cases k <;> simp [richerTruth,event_cases,extra,cause,h.1,h.2]

def derivedName : Event → Formula
  | decision true => both activation (neg (fromCause (both signal (neg mark))))
  | x => names x

theorem naming (x y : Event) :
    richerTruth true true (derivedName x) y ↔ y = x := by
  cases x <;> try cases ‹Bool›
  all_goals cases y <;> try cases ‹Bool›
  all_goals simp [derivedName,names,richerTruth,truth,number,event_cases,extra,cause]

theorem recheck (k permit : Bool) :
    (revision k permit).Interaction ∧ (revision k permit).Nomological ∧
    (revision k permit).Anomalism ∧ (revision k permit).LawLanguages ∧
    ∀ i, (revision k permit).Mental (decision i) ∧
      (revision k permit).Interacts (decision i) ∧
      ∃ d, (revision k permit).language d = physical ∧ (revision k permit).fits d (decision i) := by
  let r := revision k permit
  have j (i : Bool) : r.Mental (decision i) ∧ r.Interacts (decision i) :=
    ⟨⟨intention i,rfl,rfl,fun _ h => h⟩,
      motion,⟨publicF move,rfl,rfl,fun _ h => h⟩,Or.inl (Or.inl trivial)⟩
  have f : r.Strict (publicF signal) (publicF activation) := by
    refine ⟨Or.inl ⟨rfl,rfl⟩,?_⟩
    intro x h
    change ∃ i, x = pulse i at h
    obtain ⟨i,rfl⟩ := h
    exact ⟨decision i,Or.inl rfl,i,rfl⟩
  have g : r.Strict (publicF activation) (publicF move) := by
    refine ⟨Or.inr ⟨rfl,rfl⟩,?_⟩
    intro x h
    change ∃ i, x = decision i at h
    obtain ⟨i,rfl⟩ := h
    exact ⟨motion,Or.inl trivial,rfl⟩
  refine ⟨⟨_,j true⟩,?_,?_,?_,fun i => ⟨(j i).1,(j i).2,publicF activation,rfl,i,rfl⟩⟩
  · intro x y h
    change extra k x y at h
    cases x <;> cases y <;> simp [extra,cause] at h
    · exact ⟨_,_,f,⟨_,rfl⟩,_,rfl⟩
    exact ⟨_,_,g,⟨_,rfl⟩,rfl⟩
  · rintro d e ⟨h,_⟩
    change (d = publicF signal ∧ e = publicF activation) ∨
      (d = publicF activation ∧ e = publicF move) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [revision,model]
  rintro d e ⟨h,_⟩
  change (d = publicF signal ∧ e = publicF activation) ∨
    (d = publicF activation ∧ e = publicF move) at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [revision,model]

theorem endpoint (k permit : Bool) :
    (∃ x, (revision k permit).Mental x ∧ (revision k permit).Physical x) ↔
      (k = true ∧ permit = true) := by
  constructor
  · rintro ⟨x,⟨d,l,h,_⟩,p,g,f,u⟩
    apply Classical.byContradiction
    intro no
    cases d with
    | publicF _ => contradiction
    | intention i =>
      change x = decision i at h
      subst x
      cases p with
      | intention _ => contradiction
      | publicF z =>
        have e := (still_tied _ _ no z).2
        cases i
        · have bad := u _ (e.mpr f); simp at bad
        have bad := u _ (e.mp f); simp at bad
  rintro ⟨rfl,rfl⟩
  obtain ⟨j,n,a,l,_⟩ := recheck true true
  apply (revision true true).token_identity j n a l
  exact fun _ x _ _ => ⟨publicF (derivedName x),rfl,(naming x x).mpr rfl,fun y => (naming x y).mp⟩

theorem changed :
    extra true (pulse true) (decision false) ∧
    ¬extra true (flip (pulse true)) (flip (decision false)) ∧
    ¬extra false (pulse true) (decision false) ∧
    ¬multiple false (pulse true) ∧ multiple true (pulse true) := by
  simp [extra,cause,flip,number]

end Exchange

end Philosophy.Arguments.AnomalousMonism
end
