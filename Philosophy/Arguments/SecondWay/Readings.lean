module

public import Philosophy.Arguments.SecondWay.Reconstruction

/-!
# Aquinas — The Second Way

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.SecondWay

/-!
## Alternative premises

Can a series without a source pass every single-cause removal test?
-/

namespace Alternatives
open Reconstruction

def sever (R : Nat → Nat → Prop) (k : Nat) (on : Nat → Prop) :=
  ¬ on k ∧ ∀ j, j ≠ k → (on j ↔ ∀ i, R i j → on i)

theorem shutdown (k : Nat) : sever regress k (fun _ => False) := by
  refine ⟨id, fun j _ => ⟨fun h => False.elim h,fun h => h (j+1) (Nat.lt_succ_self j)⟩⟩

theorem intervention (k : Nat) (on : Nat → Prop) :
    (sever regress k on ∧ ∀ i, k < i → on i) ↔ (∀ i, on i ↔ k < i) := by
  constructor
  · rintro ⟨⟨off,law⟩,pres⟩ i
    refine ⟨fun hi => ?_, pres i⟩
    by_cases e : i = k
    · exact False.elim (off (e ▸ hi))
    by_cases lower : i < k
    · exact False.elim (off ((law i e).mp hi k lower))
    omega
  · intro h
    refine ⟨⟨fun hk => Nat.lt_irrefl _ ((h k).mp hk),fun j ne => ?_⟩,fun i => (h i).mpr⟩
    constructor
    · intro a i r
      exact (h i).mpr (Nat.lt_trans ((h j).mp a) r)
    · intro all
      by_cases lt : j < k
      · exact False.elim (Nat.lt_irrefl _ ((h k).mp (all k lt)))
      exact (h j).mpr (by omega)

theorem each_cut (k : Nat) :
    (¬ ∃ r, First regress r) ∧ sever regress k (fun i => k < i) ∧
     (∀ j, j ≤ k → ¬ k < j) ∧ k < k+1 :=
  ⟨endless.2.2.2.2.1, ((intervention k _).mpr (fun _ => Iff.rfl)).1,
   fun _ h => Nat.not_lt.mpr h, Nat.lt_succ_self k⟩

theorem source_cut (on : Nat → Prop) (h : sever (fun i j => i < j) 0 on) :
    ∀ i, ¬ on i := by
  intro i hi
  by_cases e : i = 0
  · exact h.1 (e ▸ hi)
  exact h.1 ((h.2 i e).mp hi 0 (by omega))

end Alternatives

/-!
## Boundary case

Can a beginningless succession still contain a first cause of the present effect?
-/

namespace Boundary
open Reconstruction

/-- Every n+1 precedes n in the recorded order. The predicate p marks
    just the links on which activity presently depends. -/
def feeds (p : Nat → Prop) (x y : Nat) := x = y+1 ∧ p y
def through (m : Nat) := feeds (fun n => n < m)
def total := feeds (fun _ => True)
def priorLife (x y : Nat) := x = y+1 ∧ 2 ≤ y
abbrev working (x : Nat) := x ≤ 2

theorem combined (x y : Nat) : total x y ↔ through 2 x y ∨ priorLife x y := by
  simp only [total, through, priorLife, feeds, and_true]
  omega

theorem trace (n : Nat) : Route total n 0 := by
  induction n with
  | zero => exact .same _
  | succ n ih => exact .step ⟨rfl,trivial⟩ ih

theorem no_cycle (p : Nat → Prop) : Acyclic (feeds p) := by
  have down : ∀ a b, Route (feeds p) a b → b ≤ a := by
    intro a b path
    induction path with
    | same => exact Nat.le_refl _
    | step h _ ih => unfold feeds at h; omega
  intro x y edge back
  have := down y x back
  unfold feeds at edge
  omega

theorem stopping (p : Nat → Prop) :
    Grounded (feeds p) 0 ↔ ∃ n, ¬p n := by
  constructor
  · intro h
    obtain ⟨r,s,_⟩ := has_source h
    exact ⟨r, fun e => s (r+1) ⟨rfl,e⟩⟩
  · rintro ⟨n,h⟩ P closed
    have back : ∀ k i, i+k=n → P i := by
      intro k
      induction k with
      | zero =>
        intro i e
        rw [Nat.add_zero] at e
        subst i
        exact closed n fun _ t => False.elim (h t.2)
      | succ k ih =>
        intro i e
        apply closed
        rintro j ⟨rfl,_⟩
        exact ih (i+1) (by omega)
    exact back n 0 (by omega)

theorem source_test (p active : Nat → Prop) (link : p 0)
    (support : Supported (feeds p) active) (live : active 0) :
    (∃ r, First (feeds p) r ∧ Route (feeds p) r 0 ∧ active r) ↔ ∃ n, ¬p n := by
  constructor
  · rintro ⟨r,f,_,_⟩
    exact ⟨r,fun e => f.1 (r+1) ⟨rfl,e⟩⟩
  · exact fun stop => first_for_effect (a:=1) ⟨rfl,link⟩
      ((stopping p).mpr stop) support live

theorem operative :
    Supported (through 2) working ∧ working 0 ∧ Grounded (through 2) 0 ∧
    First (through 2) 2 ∧ Route (through 2) 2 0 ∧ working 2 ∧
    priorLife 3 2 ∧ ¬ working 3 ∧ ¬ Supported total working := by
  have s : Supported (through 2) working := by
    intro x y h _
    unfold through feeds at h
    unfold working
    omega
  exact ⟨s, by decide, (stopping _).mpr ⟨2,by decide⟩,
    ⟨fun _ h => Nat.lt_irrefl _ h.2, 1, rfl, by decide⟩,
    .step (b:=1) ⟨rfl,by decide⟩ (.step ⟨rfl,by decide⟩ (.same _)),
    by decide, ⟨rfl,by decide⟩, by decide,
    fun h => (by decide : ¬ working 3) (h 3 2 ⟨rfl,trivial⟩ (by decide))⟩

theorem regress_test :
    Supported total (fun _ => True) ∧ ¬ Grounded total 0 ∧
    ¬ (∃ r, First total r) ∧
    ∀ k a, Supported total a → ¬a k → ¬a 0 := by
  refine ⟨fun _ _ _ _ => trivial, ?_, ?_, fun k _ s => removal s (trace k)⟩
  · intro h
    obtain ⟨n,bad⟩ := (stopping _).mp h
    exact bad trivial
  · rintro ⟨r,f⟩
    exact f.1 (r+1) ⟨rfl,trivial⟩

def after (k x : Nat) := k < x
def implements (R : Nat → Nat → Prop) (k : Nat) :=
  Supported R (fun _ => True) ∧ Supported R (after k) ∧
  ¬ after k k ∧ after k (k+1) ∧ ¬ after k 0 ∧
  ∀ i, i ≠ k → (after k i ↔ ∀ j, R j i → after k j)

theorem cut (p : Nat → Prop) (k : Nat) (edges : ∀ i, i < k → p i) :
    implements (feeds p) k := by
  have h : Supported (feeds p) (after k) := by
    rintro x y ⟨rfl,_⟩ live
    exact Nat.lt_succ_of_lt live
  refine ⟨fun _ _ _ _ => trivial, h, Nat.lt_irrefl _, Nat.lt_succ_self _,
    Nat.not_lt_zero _, fun i ne => ⟨fun on j r => h j i r on, ?_⟩⟩
  intro all
  unfold after at *
  by_cases e : i < k
  · have := all (i+1) ⟨rfl,edges i e⟩
    omega
  · omega

/-- Every inspected link and every cut up to a finite depth has the same
    data. A deeper inspection would encounter a different source status. -/
theorem finite_trace (m : Nat) :
    Grounded (through (m+1)) 0 ∧ ¬ Grounded total 0 ∧
    (∀ i j, i ≤ m → (through (m+1) j i ↔ total j i)) ∧
    ∀ k, k ≤ m → implements (through (m+1)) k ∧ implements total k := by
  refine ⟨(stopping _).mpr ⟨m+1,Nat.lt_irrefl _⟩,regress_test.2.1,?_,?_⟩
  · intro i j h
    simp only [through, total, feeds, and_true]
    omega
  · intro k h
    exact ⟨cut _ k (fun i e => by omega),cut _ k (fun _ _ => trivial)⟩

theorem opposed (m : Nat) :
    (∃ r, First (through (m+1)) r ∧ Route (through (m+1)) r 0) ∧
    ¬ (∃ r, First total r ∧ Route total r 0) := by
  obtain ⟨r,f,path,_⟩ := first_for_effect (a:=1) (active:=fun _ => True)
    ⟨rfl,Nat.zero_lt_succ m⟩ (finite_trace m).1 (fun _ _ _ _ => trivial) trivial
  exact ⟨⟨r,f,path⟩,fun ⟨x,h,_⟩ => regress_test.2.2.1 ⟨x,h⟩⟩

/-- Additional present dependence outside the recorded succession.
    None denotes an extra bearer, not the absence of a bearer. -/
def enlarged : Option Nat → Option Nat → Prop
  | none, some y => y = 2
  | some x, some y => through 2 x y
  | _, none => False

theorem fresh :
    (∀ x y, enlarged (some x) (some y) ↔ through 2 x y) ∧
    ¬ First enlarged (some 2) ∧ First enlarged none ∧
    Route enlarged none (some 0) ∧
    (∀ a, Supported enlarged a → a (some 0) → a none) := by
  have h : enlarged none (some 2) := rfl
  have i : enlarged (some 2) (some 1) := ⟨rfl,by decide⟩
  have j : enlarged (some 1) (some 0) := ⟨rfl,by decide⟩
  refine ⟨fun _ _ => Iff.rfl,fun f => f.1 none h,⟨?_,_,h⟩,
    .step h (.step i (.step j (.same _))),?_⟩
  · intro z
    cases z <;> exact id
  · exact fun _ s on => s _ _ h (s _ _ i (s _ _ j on))

end Boundary

/-!
## Related arguments

When several causes produce one observed effect, does the unity of their government establish
one first efficient cause?
-/

namespace Exchange
open Reconstruction

variable {N : Type} {R : N → N → Prop} {a b : N}

/- A sponsor may coordinate several inputs to an effect.
   Its role as an efficient cause needs a separate interpretation. -/
def Harmony (R governs : N → N → Prop) :=
  ∀ x y z, R x z → R y z → ∃ g, governs g x ∧ governs g y

def Joins (R : N → N → Prop) := Harmony R (Route R)

theorem translate {governs : N → N → Prop} (order : Harmony R governs)
    (acts : ∀ g x, governs g x → Route R g x) : Joins R := by
  intro x y z u v
  obtain ⟨g,k,l⟩ := order x y z u v
  exact ⟨g,acts g x k,acts g y l⟩

theorem separation :
    let directs := fun (g _ : Option Bool) => g = some true
    Harmony joint directs ∧ ¬Joins joint ∧ Foundation joint ∧
    (∃ r, First joint r ∧ Route joint r none) ∧ ¬UniqueFirst joint := by
  obtain ⟨f,t,h,p,q,n⟩ := two_sources
  refine ⟨fun _ _ _ _ _ => ⟨some true,rfl,rfl⟩,?_,f,
    ⟨_,p,.step t (.same _)⟩,n⟩
  intro joins
  obtain ⟨_,u,v⟩ := joins _ _ _ t h
  have wrong := (source_path u p.1).symm.trans (source_path v q.1)
  cases wrong

theorem propagate (ground : Grounded R b) (path : Route R a b) :
    Grounded R a := by
  induction path with
  | same => exact ground
  | step h _ ih => exact local_grounding.mpr ((local_grounding.mp (ih ground)).inv h)

theorem last_edge (path : Route R a b) :
    a = b ∨ ∃ z, Route R a z ∧ R z b := by
  induction path with
  | same => exact .inl rfl
  | step h _ ih =>
    rcases ih with e|⟨z,u,v⟩
    · cases e
      exact .inr ⟨_,.same _,h⟩
    · exact .inr ⟨z,.step h u,v⟩

def agreeAt (R : N → N → Prop) (b : N) :=
  ∀ x y, Source R x → Source R y → Route R x b → Route R y b → x = y

theorem meets (order : Joins R) (ground : Grounded R b) : agreeAt R b := by
  refine (ground (fun z => Grounded R z → agreeAt R z) ?_) ground
  intro z ih gz x y sx sy u v
  rcases last_edge u with e|⟨a,xa,az⟩
  · subst x
    exact (source_path v sx).symm
  rcases last_edge v with e|⟨c,yc,cz⟩
  · subst y
    exact source_path u sy
  obtain ⟨d,da,dc⟩ := order a c z az cz
  have ga := propagate gz (.step az (.same z))
  have gc := propagate gz (.step cz (.same z))
  obtain ⟨r,root,rd⟩ := has_source (propagate ga da)
  exact (ih a az ga x r sx root xa (join_routes rd da)).trans
    (ih c cz gc r y root sy (join_routes rd dc) yc)

theorem effect (order : Joins R) (edge : R a b) (ground : Grounded R b)
    {on : N → Prop} (support : Supported R on) (live : on b) :
    ∃ r, First R r ∧ Route R r b ∧ on r ∧
      ∀ s, First R s → Route R s b → s = r := by
  obtain ⟨r,t,p,l⟩ := first_for_effect edge ground support live
  exact ⟨r,t,p,l,fun s e v => meets order ground s r e.1 t.1 v p⟩

theorem worldwide (order : Joins R) (edge : R a b) (ground : Grounded R b)
    (connected : ∀ x, Productive R x → Route R x b) : UniqueFirst R := by
  obtain ⟨r,fr,_,_,only⟩ := effect order edge ground
    (on:=fun _ => True) (fun _ _ _ _ => trivial) trivial
  exact ⟨r,fr,fun x fx => only x fx (connected x fx.2)⟩

/- 3 operates through 1 and 2 to produce 0. An additional line may
leave 5 productive in an entirely separate part of the order. -/
def works (extra : Prop) (x y : Nat) :=
  ((x = 1 ∨ x = 2) ∧ y = 0) ∨
  (x = 3 ∧ (y = 1 ∨ y = 2)) ∨ (extra ∧ x = 5 ∧ y = 4)

def directs (g x : Nat) := (g = 3 ∧ (x = 3 ∨ x = 1 ∨ x = 2)) ∨ (g = 5 ∧ x = 5)

theorem design (extra : Prop) :
    Harmony (works extra) directs ∧
    (∀ g x, directs g x → Route (works extra) g x) ∧ Grounded (works extra) 0 := by
  constructor
  · intro x y z u v
    by_cases h : z = 4
    · exact ⟨5,by grind [works,directs],by grind [works,directs]⟩
    · exact ⟨3,by grind [works,directs],by grind [works,directs]⟩
  constructor
  · rintro g x (⟨rfl,rfl|h⟩|⟨rfl,rfl⟩)
    · exact .same _
    · exact .step (.inr (.inl ⟨rfl,h⟩)) (.same _)
    · exact .same _
  · intro P h
    have u := h 3 (by grind [works])
    have v := h 1 (by grind [works])
    have w := h 2 (by grind [works])
    exact h 0 (by grind [works])

theorem separate_orders (extra : Prop) :
    let r := works extra
    Joins r ∧ First r 3 ∧ Route r 3 0 ∧ agreeAt r 0 ∧
    (UniqueFirst r ↔ ¬extra) := by
  obtain ⟨ord,eff,g⟩ := design extra
  have j := translate ord eff
  have e : works extra 1 0 := .inl ⟨.inl rfl,rfl⟩
  have f : works extra 3 1 := .inr (.inl ⟨rfl,.inl rfl⟩)
  have fr : First (works extra) 3 := ⟨by grind [Source,works],1,f⟩
  refine ⟨j,fr,.step f (.step e (.same _)),meets j g,?_,?_⟩
  · rintro ⟨r,_,u⟩ h
    have t : First (works extra) 5 :=
      ⟨by grind [Source,works],4,.inr (.inr ⟨h,rfl,rfl⟩)⟩
    have eq := (u _ fr).trans (u _ t).symm
    contradiction
  · intro h
    apply worldwide j e g
    rintro x ⟨y,a⟩
    rcases a with ⟨b,_⟩|⟨rfl,_⟩|⟨t,_⟩
    · exact .step (.inl ⟨b,rfl⟩) (.same _)
    · exact .step f (.step e (.same _))
    · exact (h t).elim

theorem live_scope (extra : Prop) :
    let live := fun i : Nat => i ≤ 3
    Supported (works extra) live ∧ live 0 ∧
    (∀ x, First (works extra) x → live x → x = 3) ∧
    (extra → First (works extra) 5 ∧ ¬ live 5) := by
  refine ⟨by grind [Supported,works],Nat.zero_le _,?_,?_⟩
  · intro x u h
    obtain ⟨s,y,e⟩ := u
    have a := s 3
    grind [works]
  · intro t
    exact ⟨⟨by grind [Source,works],4,.inr (.inr ⟨t,rfl,rfl⟩)⟩,by decide⟩

def input (two : Bool) (i : Nat) := if two then i % 2 else 0
def ladder (two : Bool) (x y : Nat) :=
  2 ≤ y ∧ (x = y+1 ∨ x = input two y)

theorem rails (two : Bool) :
    Joins (ladder two) ∧ Acyclic (ladder two) ∧
    Supported (ladder two) (fun _ => True) ∧ ¬ Grounded (ladder two) 2 := by
  have next (y : Nat) (h : 2 ≤ y) :
      Route (ladder two) (input two y) (y+1) := by
    have e : input two y = input two (y+2) := by unfold input; split <;> omega
    exact .step (b:=y+2) ⟨by omega,.inr e⟩ (.step ⟨by omega,.inl rfl⟩ (.same _))
  refine ⟨?_,?_,fun _ _ _ _ => trivial,?_⟩
  · rintro x y z ⟨h,a⟩ ⟨_,b⟩
    refine ⟨input two z,?_,?_⟩
    · rcases a with rfl|rfl
      · exact next z h
      · exact .same _
    · rcases b with rfl|rfl
      · exact next z h
      · exact .same _
  · have down : ∀ x y, Route (ladder two) x y → 2 ≤ x → 2 ≤ y ∧ y ≤ x := by
      intro x y path
      induction path with
      | same => exact fun h => ⟨h,Nat.le_refl _⟩
      | @step a b c h _ ih =>
        intro big
        obtain ⟨u,v⟩ := ih h.1
        unfold ladder input at h
        split at h <;> omega
    rintro x y ⟨big,k⟩ path
    have := down _ _ path big
    unfold input at k
    split at k <;> omega
  · intro g
    apply (Nat.lt_irrefl 2)
    apply g (fun i => i < 2)
    intro y h
    by_cases k : 2 ≤ y
    · have := h (y+1) ⟨k,.inl rfl⟩
      omega
    · omega

theorem alternating :
    First (ladder true) 0 ∧ First (ladder true) 1 ∧
    Route (ladder true) 0 2 ∧ Route (ladder true) 1 2 ∧
    ¬agreeAt (ladder true) 2 := by
  have u : ladder true 0 2 := ⟨by decide,.inr rfl⟩
  have v : ladder true 1 3 := ⟨by decide,.inr rfl⟩
  have a : Source (ladder true) 0 := fun _ h => (by decide : ¬2 ≤ 0) h.1
  have b : Source (ladder true) 1 := fun _ h => (by decide : ¬2 ≤ 1) h.1
  have p := Route.step u (.same _)
  have q := Route.step v (.step ⟨by decide,.inl rfl⟩ (.same 2))
  exact ⟨⟨a,_,u⟩,⟨b,_,v⟩,p,q,fun h => Nat.zero_ne_one (h _ _ a b p q)⟩

theorem single :
    CommonOrigin (ladder false) ∧ UniqueFirst (ladder false) ∧
    Route (ladder false) 0 2 ∧ ¬ Grounded (ladder false) 2 := by
  have ancestor (x : Nat) (h : Productive (ladder false) x) :
      Route (ladder false) 0 x := by
    obtain ⟨y,big,k⟩ := h
    rcases k with rfl|rfl
    · exact .step ⟨by omega,.inr rfl⟩ (.same _)
    · exact .same _
  refine ⟨fun x y u v => ⟨0,ancestor x u,ancestor y v⟩,
    ⟨0,⟨fun _ h => (by decide : ¬2 ≤ 0) h.1,2,by decide,.inr rfl⟩,
      fun _ h => (source_path (ancestor _ h.2) h.1).symm⟩,
    .step ⟨by decide,.inr rfl⟩ (.same _),(rails false).2.2.2⟩

theorem no_start :
    CommonOrigin regress ∧ Joins regress ∧ Supported regress (fun _ => True) ∧
    ¬∃ r, First regress r := by
  have h (x y : Nat) : ∃ z, Route regress z x ∧ Route regress z y :=
    ⟨x+y+1,.step (by unfold regress; omega) (.same _),
      .step (by unfold regress; omega) (.same _)⟩
  exact ⟨fun x y _ _ => h x y,fun x y _ _ _ => h x y,
    endless.2.2.2.1,endless.2.2.2.2.1⟩

/- Schemes assign a governor to every productive item. Compare feasible
schemes for this same order. -/
def Monarchy (R : N → N → Prop) (u : N → N) :=
  ∀ x y, Productive R x → Productive R y → u x = u y

def Best (feasible : (N → N) → Prop) (better : (N → N) → (N → N) → Prop)
    (chosen : N → N) := feasible chosen ∧ ∀ v, feasible v → ¬better v chosen

theorem order_argument (feasible : (N → N) → Prop)
    (better : (N → N) → (N → N) → Prop) (u : N → N)
    (best : Best feasible better u)
    (possible : ∃ v, feasible v ∧ Monarchy R v)
    (preference : ∀ v w, feasible v → feasible w → Monarchy R v →
      ¬Monarchy R w → better v w) :
    Monarchy R u ∧ Harmony R (fun g x => g = u x) := by
  obtain ⟨v,f,s⟩ := possible
  have one : Monarchy R u := Classical.byContradiction
    (fun n => best.2 v f (preference _ _ f best.1 s n))
  exact ⟨one, fun x y z a b => ⟨u x,rfl,one x y ⟨z,a⟩ ⟨z,b⟩⟩⟩

theorem direct_reach (u : N → N) (one : Monarchy R u)
    (exec : ∀ x, Productive R x → Route R (u x) x) (edge : R a b) :
    UniqueFirst R ∧ First R (u a) ∨ ¬Acyclic R := by
  by_cases clean : Acyclic R
  · have src : Source R (u a) := by
      intro v e
      have back := exec v ⟨_,e⟩
      rw [one v a ⟨_,e⟩ ⟨_,edge⟩] at back
      exact clean _ _ e back
    have t : First R (u a) := ⟨src,productive_upstream (exec a ⟨_,edge⟩) ⟨_,edge⟩⟩
    refine .inl ⟨⟨u a,t,fun y hy => ?_⟩,t⟩
    exact (source_path (exec y hy.2) hy.1).symm.trans (one _ _ hy.2 ⟨_,edge⟩)
  · exact .inr clean

theorem test_plans :
    let mono := Monarchy joint
    let governor := fun _ : Option Bool => some true
    let better := fun v w => mono v ∧ ¬ mono w
    Best (fun _ => True) better governor ∧ mono governor ∧
    ¬UniqueFirst joint ∧ ¬mono id ∧
    Best (fun w => w = id) better id ∧
    Best (fun _ => True) (fun _ _ => False) (id : Option Bool → Option Bool) := by
  have m : Monarchy joint (fun _ => some true) := fun _ _ _ _ => rfl
  have bad : ¬Monarchy joint id := by
    intro k
    have eq := k _ _ ⟨_,two_sources.2.1⟩ ⟨_,two_sources.2.2.1⟩
    cases eq
  exact ⟨⟨trivial,fun _ _ h => h.2 m⟩,m,two_sources.2.2.2.2.2,bad,
    ⟨rfl,fun _ e h => bad (e ▸ h.1)⟩,⟨trivial,fun _ _ h => h⟩⟩

theorem still_endless :
    let r := ladder false
    let u := fun _ : Nat => 0
    Monarchy r u ∧ (∀ x, Productive r x → Route r (u x) x) ∧
    UniqueFirst r ∧ First r 0 ∧ ¬Grounded r 2 ∧
    ∀ on, Supported r on → on 2 → on 0 := by
  have law : Monarchy (ladder false) (fun _ => 0) := fun _ _ _ _ => rfl
  have reach : ∀ x, Productive (ladder false) x → Route (ladder false) 0 x := by
    rintro x ⟨y,big,rfl|rfl⟩
    · exact .step ⟨by omega,.inr rfl⟩ (.same _)
    · exact .same _
  have e : ladder false 0 2 := ⟨by decide,.inr rfl⟩
  have h := (direct_reach _ law reach e).resolve_right
    (fun k => k (rails false).2.1)
  exact ⟨law,reach,h.1,h.2,single.2.2.2,fun _ s => s _ _ e⟩

end Exchange

end Philosophy.Arguments.SecondWay
end
