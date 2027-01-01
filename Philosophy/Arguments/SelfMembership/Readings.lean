module

public import Philosophy.Arguments.SelfMembership.Reconstruction

/-!
# Russell — Self-membership

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.SelfMembership

/-!
## Alternative premises

Does taking the power set after diagonal separation preserve all the original members?
-/

namespace Alternatives
open Reconstruction
variable {U : Type} {m : U → U → Prop} {a b r : U}
def inc (m : U → U → Prop) (a b : U) := ∀ x, m x a → m x b
def power (m : U → U → Prop) (a b : U) := ∀ x, m x b ↔ inc m x a

theorem escape (s : Separates m a (Diagonal m) r) (inB : m r b) :
    ¬ inc m b a := fun h => (outside s).2 (h r inB)

theorem power_escape (s : Separates m a (Diagonal m) r) (h : power m a b) :
    ¬ inc m b a :=
  escape s ((h r).mpr (fun x hx => ((s x).mp hx).1))

theorem upward_iff (h : power m a b) :
    inc m a b ↔ ∀ x, m x a → inc m x a :=
  ⟨fun f x hx => (h x).mp (f x hx), fun f x hx => (h x).mpr (f x hx)⟩

-- Codes for ∅, {∅}, {{∅}}, {∅,{∅}}, {∅,{{∅}}}.
def table (x a : Fin 5) : Prop :=
  (x = 0 ∧ (a = 1 ∨ a = 3 ∨ a = 4)) ∨ (x = 1 ∧ (a = 2 ∨ a = 3)) ∨ (x = 2 ∧ a = 4)

theorem contrast :
    Extensional table ∧ power table 2 4 ∧ ¬inc table 2 4 ∧
    power table 1 3 ∧ inc table 1 3 ∧
    Separates table 2 (Diagonal table) 2 ∧ Separates table 1 (Diagonal table) 1 := by
  unfold Extensional power inc Separates Represents Diagonal table
  simp +decide
end Alternatives

/-!
## Boundary case

Can the same diagonal subset return after taking the power set twice?
-/

namespace Boundary
open Reconstruction
variable {U : Type} {m : U → U → Prop} {a b c d r s t : U}
def Sub (m : U → U → Prop) (a b : U) := ∀ x, m x a → m x b
def Power (m : U → U → Prop) (a b : U) := ∀ x, m x b ↔ Sub m x a
def Single (m : U → U → Prop) (s d : U) := ∀ x, m x s ↔ x = d
def Selected (m : U → U → Prop) (z : U) := ∃ x, Single m z x ∧ ¬m z x

theorem carried (ab : Power m a b) (ra : Separates m a (Diagonal m) r) :
    m r b ∧ ¬m r a :=
  ⟨(ab r).mpr (fun x h => ((ra x).mp h).1), (outside ra).2⟩

theorem extra_escape (sep : Separates m a (Selected m) d) (one : Single m s d) :
    ¬m s d ∧ ¬m s a ∧ ¬m s s := by
  have no : ¬m s d := by
    intro h
    obtain ⟨x,other,out⟩ := ((sep s).mp h).2
    have e := (other d).mp ((one d).mpr rfl)
    exact out (e ▸ h)
  have out : ¬m s a := fun h => no ((sep s).mpr ⟨h,d,one,no⟩)
  exact ⟨no,out,fun h => no ((one s).mp h ▸ h)⟩

theorem changed (ab : Power m a b) (bc : Power m b c)
    (sep : Separates m a (Selected m) d) (one : Single m s d)
    (ra : Separates m a (Diagonal m) r) (tc : Separates m c (Diagonal m) t) :
    m d b ∧ m s c ∧ m s t ∧ ¬m s r ∧ t ≠ r := by
  have db := (ab d).mpr (fun x h => ((sep x).mp h).1)
  have sc := (bc s).mpr (fun x h => (one x).mp h ▸ db)
  have no := extra_escape sep one
  have st := (tc s).mpr ⟨sc,no.2.2⟩
  have nr : ¬m s r := fun h => no.2.1 ((ra s).mp h).1
  exact ⟨db,sc,st,nr,fun e => nr (e ▸ st)⟩
theorem reciprocal (ab : Power m a b) (bc : Power m b c)
    (ra : Separates m a (Diagonal m) r) (tc : Separates m c (Diagonal m) t)
    (back : t = r) : m a b ∧ m b a := by
  have bad := carried ab ra
  have nb : ¬m b b := fun h => bad.2 ((ab b).mp h r bad.1)
  have bt := (tc b).mpr ⟨(bc b).mpr (fun _ h => h),nb⟩
  exact ⟨(ab a).mpr (fun _ h => h), ((ra b).mp (back ▸ bt)).1⟩

def Route (m : U → U → Prop) (a b c : U) :=
  Extensional m ∧ Power m a b ∧ Power m b c ∧
  Separates m a (Diagonal m) a ∧ Separates m b (Diagonal m) b ∧
  Separates m c (Diagonal m) c

theorem singletons_only :
    Route (@Ne Bool) false true false ∧
    (∀ x : Bool, ∃ y, Single (@Ne Bool) y x) ∧
    ¬∃ d, Separates (@Ne Bool) false (Selected (@Ne Bool)) d := by
  unfold Route Extensional Power Sub Separates Diagonal Represents Selected Single
  simp +decide

-- 0 is empty, 1 = {0,2}, 2 = {0,1}.
def tri (x y : Fin 3) := y ≠ 0 ∧ x ≠ y

theorem separation_only :
    Route tri 1 2 1 ∧ Separates tri 1 (Selected tri) 0 ∧ ¬∃ s, Single tri s 0 := by
  unfold Route Extensional Power Sub Separates Diagonal Represents Selected Single tri
  simp +decide

-- Add the singleton of the empty object and retain the cycle.
def five (x y : Fin 5) :=
  (x = 0 ∧ y ≠ 0) ∨ (x = 1 ∧ (y = 3 ∨ y = 4)) ∨ (x = 2 ∧ y = 3) ∨
  (x = 3 ∧ (y = 2 ∨ y = 4))

theorem cyclic_change :
    Route five 2 3 4 ∧ Separates five 2 (Selected five) 0 ∧ Single five 1 0 ∧
    five 2 3 ∧ five 3 2 ∧ ¬five 2 4 ∧ five 1 4 ∧ ¬five 1 2 := by
  unfold Route Extensional Power Sub Separates Diagonal Represents Selected Single five
  simp +decide
def four (x y : Fin 4) :=
  (x = 0 ∧ y ≠ 0) ∨ (x = 1 ∧ (y = 2 ∨ y = 3)) ∨
  (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)

theorem unrelated_singleton :
    Route four 2 3 2 ∧ four 0 3 ∧ Single four 1 0 ∧
    ¬∃ d, Separates four 2 (Selected four) d := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Route Extensional Power Sub Separates Diagonal Represents four; simp +decide
  · exact .inl ⟨rfl,by decide⟩
  · unfold Single four; simp +decide
  · rintro ⟨d,sep⟩
    have h : four 1 d := (sep 1).mpr ⟨by unfold four; decide,0,
      by unfold Single four; simp +decide, by unfold four; decide⟩
    have z : four 0 d := by unfold four at *; grind
    obtain ⟨x,g,_⟩ := ((sep 0).mp z).2
    have fail := (g x).mpr rfl
    simp [four] at fail

-- D itself has a member. 0 is empty, 1 = {0}, 2 = {1}, 3 = {0,2},
-- 4 = {2} and 5 = {0,1,3,4}.
def six (x y : Fin 6) :=
  (x = 0 ∧ (y = 1 ∨ y = 3 ∨ y = 5)) ∨ (x = 1 ∧ (y = 2 ∨ y = 5)) ∨
  (x = 2 ∧ (y = 3 ∨ y = 4)) ∨ ((x = 3 ∨ x = 4) ∧ y = 5)

theorem nonempty_d :
    Route six 2 3 5 ∧ Separates six 2 (Selected six) 2 ∧ six 1 2 ∧
    Single six 4 2 ∧ six 4 5 ∧ ¬six 4 2 := by
  unfold Route Extensional Power Sub Separates Diagonal Represents Selected Single six
  simp +decide
end Boundary

/-!
## Related arguments

Can one keep a single extension for every concept by exempting the extension from its own
membership test?
-/

namespace Exchange

open Reconstruction

variable {U : Type}
abbrev Ext (U : Type) := (U → Prop) → U
def raw (e : Ext U) (x y : U) := ∃ f, e f = y ∧ f x
def mem (e : Ext U) (x y : U) := x ≠ y ∧ raw e x y
def law (e : Ext U) := ∀ f g, e f = e g ↔ ∀ x, f x ↔ g x
def agree (e : Ext U) (f g : U → Prop) :=
  ∀ x, x ≠ e f → x ≠ e g → (f x ↔ g x)
def revised (e : Ext U) := ∀ f g, e f = e g ↔ agree e f g

theorem old (e : Ext U) (h : law e) (f : U → Prop) : Represents (raw e) f (e f) := by
  intro x
  exact ⟨fun ⟨g,eq,hg⟩ => ((h g f).mp eq x).mp hg, fun hf => ⟨f,rfl,hf⟩⟩

theorem russell (e : Ext U) : ¬law e := fun h =>
  single_instance (mem := raw e) ⟨_,old e h _⟩

theorem restricted (e : Ext U) (h : revised e) (f : U → Prop) (x : U) :
    mem e x (e f) ↔ x ≠ e f ∧ f x := by
  constructor
  · rintro ⟨ne,g,eq,hg⟩
    exact ⟨ne,((h g f).mp eq x (eq.symm ▸ ne) ne).mp hg⟩
  · exact fun ⟨ne,hf⟩ => ⟨ne,f,rfl,hf⟩

theorem breaks (e : Ext U) (x : U) :
    Diagonal (mem e) x ∧ ¬mem e x x ∧
    ¬Represents (mem e) (Diagonal (mem e)) x :=
  let no : ¬mem e x x := fun h => h.1 rfl
  ⟨no,no,fun h => single_instance ⟨x,h⟩⟩

def shifted (m : U → U → Prop) (i : U → U) (y : U) :=
  ∃ x, i x = y ∧ ¬m y x

theorem displaced (m : U → U → Prop) (i : U → U)
    (inj : Function.Injective i) (off : ∀ x, i x ≠ x) :
    ¬∃ a, ∀ y, m y a ↔ y ≠ a ∧ shifted m i y := by
  rintro ⟨a,ha⟩
  have bad : m (i a) a ↔ ¬m (i a) a := by
    constructor
    · intro h
      obtain ⟨_,x,eq,hx⟩ := (ha _).mp h
      have xx := inj eq
      subst x
      exact hx
    · exact fun h => (ha _).mpr ⟨off a,a,rfl,h⟩
  exact Reconstruction.contradiction bad.mp bad.mpr

def zero (e : Ext U) := e (fun _ => False)
def full (e : Ext U) := e (fun _ => True)
def one (e : Ext U) (x : U) := e (fun y => y = x)

variable (e : Ext U) (h : revised e)
include h

theorem away {x : U} (ne : x ≠ zero e) : x ≠ one e x ∧ one e x ≠ zero e := by
  have neg : x ≠ one e x := by
    intro hx
    have eq : one e x = zero e :=
      (h _ _).mpr fun y hn _ => ⟨fun hy => hn (hy.trans hx),False.elim⟩
    exact ne (hx.trans eq)
  exact ⟨neg,fun he => ((h _ _).mp he x neg ne).mp rfl⟩

theorem distinct {x y : U} (ne : x ≠ zero e) (eq : one e x = one e y) : x = y :=
  let a := (away e h ne).1
  ((h _ _).mp eq x a (fun k => a (k.trans eq.symm))).mp rfl

theorem extremes {b : U} (nb : b ≠ zero e) : full e ≠ zero e :=
  fun eq => ((h _ _).mp eq b (fun k => nb (k.trans eq)) nb).mp trivial

theorem unused {x : U} (ne : x ≠ zero e) : full e ≠ one e x := by
  intro eq
  have nz := (away e h ne).2.symm
  exact ne (((h _ _).mp eq _ (fun k => nz (k.trans eq)) nz).mp trivial).symm

omit h in
noncomputable def code (e : Ext U) (x : U) : U := by
  classical
  exact if x = zero e then full e else one e x

theorem coding {b : U} (nb : b ≠ zero e) :
    Function.Injective (code e) ∧ ∀ x, code e x ≠ x := by
  constructor
  · intro x y eq
    by_cases hx : x = zero e <;> by_cases hy : y = zero e <;> simp [code,hx,hy] at eq
    · exact hx.trans hy.symm
    · exact (unused e h hy eq).elim
    · exact (unused e h hx eq.symm).elim
    · exact distinct e h hx eq
  · intro x
    by_cases hx : x = zero e
    · simp [code,hx,extremes e h nb]
    · simpa [code,hx] using (away e h hx).1.symm

theorem monism (x : U) : x = zero e := by
  by_cases hx : x = zero e
  · exact hx
  obtain ⟨inj,off⟩ := coding e h hx
  exact (displaced (mem e) (code e) inj off ⟨_, restricted e h _⟩).elim

omit h in
theorem survives : revised (fun (_ : Unit → Prop) => ()) := by
  intro f g
  exact ⟨fun _ x hx _ => (hx rfl).elim,fun _ => rfl⟩

omit h

def predN : Nat → Nat → Prop
| 0,_ => False
| 1,_ => True
| n+2,x => n+1 = x

def rel (x y : Nat) : Prop := x ≠ y ∧ ∃ i, i = y ∧ predN i x

theorem limited (i j : Nat) :
    i = j ↔ ∀ x, x ≠ i → x ≠ j → (predN i x ↔ predN j x) := by
  constructor
  · rintro rfl x _ _
    exact Iff.rfl
  · intro a
    match i,j with
    | 0,0 | 1,1 => rfl
    | 0,1 | 1,0 => have := a 2 (by decide) (by decide); simp [predN] at this
    | 0,n+2 => exact ((a (n+1) (by omega) (by omega)).mpr rfl).elim
    | n+2,0 => exact ((a (n+1) (by omega) (by omega)).mp rfl).elim
    | 1,n+2 =>
      have b : n+1 = 0 := (a 0 (by omega) (by omega)).mp trivial
      omega
    | n+2,1 =>
      have b : n+1 = 0 := (a 0 (by omega) (by omega)).mpr trivial
      omega
    | n+2,m+2 =>
      by_cases hh : n ≤ m
      · have b : m+1 = n+1 := (a (n+1) (by omega) (by omega)).mp rfl
        omega
      · have b : n+1 = m+1 := (a (m+1) (by omega) (by omega)).mpr rfl
        omega

theorem local_equation (i x : Nat) : rel x i ↔ x ≠ i ∧ predN i x :=
  ⟨fun ⟨ne,_,h,k⟩ => ⟨ne,h ▸ k⟩,fun ⟨ne,k⟩ => ⟨ne,i,rfl,k⟩⟩

theorem direct (x : Nat) :
    (predN 1 x ↔ Diagonal rel x) ∧ (rel x 1 ↔ x ≠ 1 ∧ Diagonal rel x) := by
  have d : Diagonal rel x := fun h => h.1 rfl
  exact ⟨⟨fun _ => d,fun _ => trivial⟩,
    ⟨fun h => ⟨h.1,d⟩,fun h => (local_equation _ _).mpr ⟨h.1,trivial⟩⟩⟩

theorem absent : ¬∃ i, ∀ x, predN i x ↔ shifted rel Nat.succ x := by
  rintro ⟨i,h⟩
  apply displaced rel Nat.succ (fun _ _ => Nat.succ.inj) (fun x => by omega)
  exact ⟨i,fun x => by rw [local_equation,h]⟩

theorem one_direction :
    (∀ x : Bool, x ≠ false → x ≠ true → (False ↔ True)) ∧
    false ≠ true := by
  refine ⟨?_,by decide⟩
  intro x hx hy
  cases x <;> contradiction

theorem raw_failure (m : U → U → Prop) (i : U → U)
    (inj : Function.Injective i) (off : ∀ x, i x ≠ x) :
    ¬∃ a, ∀ y, y ≠ a → (m y a ↔ shifted m i y) := by
  rintro ⟨a,ha⟩
  have bad : m (i a) a ↔ ¬m (i a) a := by
    constructor
    · intro h
      obtain ⟨x,eq,hx⟩ := (ha _ (off a)).mp h
      have xx := inj eq
      subst x
      exact hx
    · exact fun h => (ha _ (off a)).mpr ⟨a,rfl,h⟩
  exact Reconstruction.contradiction bad.mp bad.mpr

theorem raw_monism (f : Ext U) (rev : revised f) (x : U) : x = zero f := by
  by_cases hx : x = zero f
  · exact hx
  obtain ⟨inj,off⟩ := coding f rev hx
  let p := shifted (raw f) (code f)
  apply False.elim
  apply raw_failure (raw f) (code f) inj off
  refine ⟨f p,fun y ne => ⟨?_,fun hy => ⟨p,rfl,hy⟩⟩⟩
  exact fun h => ((restricted f rev p y).mp ⟨ne,h⟩).2

end Exchange

end Philosophy.Arguments.SelfMembership
end
