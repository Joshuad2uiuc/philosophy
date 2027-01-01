module

public import Std

/-!
# Aristotle — Noncontradiction

If a word keeps the same definition, must every application exclude its denial?
-/

@[expose] public section
namespace Philosophy.Arguments.Noncontradiction

namespace Reconstruction

/-- Independent support for an affirmation and for its contradictory.
These bits describe object-language truth, or, separately, judgment. -/
structure Value where
  yes : Bool
  no : Bool
  deriving DecidableEq

def positive : Value := ⟨true,false⟩
def negative : Value := ⟨false,true⟩
def both : Value := ⟨true,true⟩
def neither : Value := ⟨false,false⟩

def neg (v : Value) : Value := ⟨v.no,v.yes⟩
def conj (v w : Value) : Value := ⟨v.yes && w.yes, v.no || w.no⟩
def Glut (v : Value) := v.yes = true ∧ v.no = true
def Answered (v : Value) := v.yes = true ∨ v.no = true

theorem glut_eq (v : Value) : Glut v ↔ v = both := by
  rcases v with ⟨a,b⟩
  simp [Glut,both]

/-- Truth of the familiar sentence can coexist with its falsity. -/
theorem formula_status (v : Value) :
    ((neg (conj v (neg v))).yes = true ↔ Answered v) ∧
    ((neg (conj v (neg v))).no = true ↔ Glut v) := by
  simp [neg,conj,Glut,Answered,or_comm]

inductive Formula (A : Type) where
  | atom (a : A)
  | deny (p : Formula A)
  | joint (p q : Formula A)

variable {A X : Type}

def eval (v : A → Value) : Formula A → Value
  | .atom a => v a
  | .deny p => neg (eval v p)
  | .joint p q => conj (eval v p) (eval v q)

theorem composition (v : A → Value) :
    (∀ p, ¬ Glut (eval v p)) ↔ ∀ a, ¬ Glut (v a) := by
  constructor
  · exact fun h a => h (.atom a)
  · intro h p
    induction p with
    | atom a => exact h a
    | deny p ih => exact fun g => ih ⟨g.2,g.1⟩
    | joint p q ih jh =>
      rintro ⟨up,down⟩
      simp only [eval,conj,Bool.and_eq_true,Bool.or_eq_true] at up down
      rcases down with left | right
      · exact ih ⟨up.1,left⟩
      · exact jh ⟨up.2,right⟩

/-- A case fixes subject, time and respect. R relates the alternatives
on which the essential conditions for this answer must hold. -/
def Consistent (m : X → Value) := ∀ x, ¬ Glut (m x)
def Everywhere (m : X → Value) := ∀ x, Glut (m x)
def Distinguishes (m : X → Value) := ∃ x, m x ≠ neg (m x)

def Signifies (m d : X → Value) := ∀ x, m x = d x
def Stable (r : X → X → Prop) (d : X → Value) :=
  ∀ x, (d x).yes = true → ∀ y, r x y → (d y).yes = true

/-- A supported denial requires a countercase in which affirmation fails.
This is a bridge from object negation to metalinguistic exclusion. -/
def Countercase (r : X → X → Prop) (d : X → Value) :=
  ∀ x, (d x).no = true → ∃ y, r x y ∧ (d y).yes = false

theorem difference (m : X → Value) (diff : Distinguishes m) : ¬ Everywhere m := by
  obtain ⟨x, hx⟩ := diff
  intro all
  apply hx
  rw [(glut_eq _).mp (all x)]
  rfl

theorem elenchus (r : X → X → Prop) (m d : X → Value)
    (definition : Signifies m d) (fixed : Stable r d) (witness : Countercase r d) :
    Consistent m := by
  intro x
  rw [definition x]
  rintro ⟨yes,no⟩
  obtain ⟨y,related,miss⟩ := witness x no
  have h := fixed x yes y related
  simp [h] at miss

theorem boundary (r : X → X → Prop) (m d : X → Value)
    (refl : ∀ x, r x x) (definition : Signifies m d) (fixed : Stable r d) :
    Consistent m ↔ Countercase r d := by
  constructor
  · intro coherent x no
    refine ⟨x,refl x,?_⟩
    have h := coherent x
    rw [definition x] at h
    cases up : (d x).yes
    · rfl
    · exact False.elim (h ⟨up,no⟩)
  · exact elenchus r m d definition fixed

/-- The same argument must cover every atom to establish the unrestricted
result in this fragment. -/
theorem coverage (r : A → X → X → Prop) (m d : A → X → Value)
    (refl : ∀ a x, r a x x) (definition : ∀ a, Signifies (m a) (d a))
    (fixed : ∀ a, Stable (r a) (d a)) :
    (∀ x p, ¬ Glut (eval (fun a => m a x) p)) ↔ ∀ a, Countercase (r a) (d a) := by
  constructor
  · exact fun h a => (boundary _ _ _ (refl a) (definition a) (fixed a)).mp
      (fun x => h x (.atom a))
  · intro h x
    exact (composition _).mpr (fun a => elenchus _ _ _ (definition a) (fixed a) (h a) x)

/-- One way to ground the contested bridge uses a classifier with a
single output at each case. It is an extra assumption about the evidence. -/
def binary (test : X → Bool) (x : X) : Value := ⟨test x, !(test x)⟩

theorem classification (r : X → X → Prop) (test : X → Bool)
    (refl : ∀ x, r x x) (rigid : ∀ x y, r x y → test x = test y) :
    Stable r (binary test) ∧ Countercase r (binary test) := by
  constructor
  · exact fun x hx y h => (rigid x y h).symm.trans hx
  · intro x no
    exact ⟨x,refl x,by simpa [binary] using no⟩

namespace Definition

/-- Two clear cases and an overlap. Every case is an animal. -/
inductive Case where | clear | disputed | beast
  deriving DecidableEq
open Case

def animal (_ : Case) := positive
def biped (c : Case) : Value := ⟨decide (c ≠ beast),decide (c ≠ clear)⟩
def defining (c : Case) := conj (animal c) (biped c)
def human : Case → Value
  | clear => positive
  | disputed => both
  | beast => negative
def related (x y : Case) := (x = beast ↔ y = beast)

theorem overlap : Signifies human defining ∧ Distinguishes human ∧
    (∀ x, related x x) ∧ related clear disputed ∧ Stable related defining ∧
    (∀ x, Answered (human x)) ∧ Glut (human disputed) ∧
    ¬ Countercase related defining ∧ ¬ Everywhere human := by
  have same : Signifies human defining := by intro x; cases x <;> rfl
  have diff : Distinguishes human := ⟨clear,by decide⟩
  have refl : ∀ x, related x x := fun _ => Iff.rfl
  have stable : Stable related defining := by
    intro x hx y rel
    simp [defining,conj,animal,positive,biped] at hx ⊢
    exact fun e => hx (rel.mpr e)
  have bad : Glut (human disputed) := ⟨rfl,rfl⟩
  exact ⟨same,diff,refl,by simp [related],stable,
    (by intro c; cases c <;> simp [Answered,human,positive,negative,both]), bad,
    fun h => (boundary _ _ _ refl same stable).mpr h disputed bad, difference _ diff⟩

/-- Keeping the same animal predicate and using a determinate biped
classifier changes the result at precisely the disputed case. -/
def strictBiped (x : Case) := binary (fun c => decide (c ≠ beast)) x

theorem strict_reading : Stable related strictBiped ∧ Countercase related strictBiped ∧
    Consistent (fun x => conj (animal x) (strictBiped x)) ∧
    (∀ x, x ≠ disputed → strictBiped x = human x) ∧
    strictBiped disputed ≠ human disputed := by
  have checks : Stable related strictBiped ∧ Countercase related strictBiped := by
    apply classification
    · exact fun _ => Iff.rfl
    · intro x y h
      simp [related] at h
      simp [h]
  have agrees : Signifies (fun x => conj (animal x) (strictBiped x)) strictBiped := by
    intro x
    cases x <;> rfl
  refine ⟨checks.1, checks.2, elenchus _ _ _ agrees checks.1 checks.2, ?_, by decide⟩
  intro x ne
  cases x
  · rfl
  · contradiction
  · rfl

end Definition

/-- Practical judgments and acts can come apart. A policy is responsive
when differences in choice require differences in the recorded judgment. -/
def Responsive (judge : A → Value) (take : A → Prop) :=
  ∀ a b, judge a = judge b → (take a ↔ take b)

def Discriminates (take : A → Prop) := ∃ a b, take a ∧ ¬ take b

theorem practical_iff (judge : A → Value) :
    (∃ take, Responsive judge take ∧ Discriminates take) ↔
    ∃ a b, judge a ≠ judge b := by
  constructor
  · rintro ⟨take,policy,a,b,ha,hb⟩
    exact ⟨a,b,fun e => hb ((policy a b e).mp ha)⟩
  · rintro ⟨a,b,ne⟩
    refine ⟨fun x => judge a = judge x, ?_, a,b,rfl,ne⟩
    intro x y e
    change judge a = judge x ↔ judge a = judge y
    rw [e]

theorem practical (judge : A → Value) (take : A → Prop)
    (policy : Responsive judge take) (contrast : Discriminates take) :
    ¬ Everywhere judge := by
  obtain ⟨a,b,ne⟩ := (practical_iff judge).mp ⟨take,policy,contrast⟩
  exact fun h => ne (((glut_eq _).mp (h a)).trans ((glut_eq _).mp (h b)).symm)

/-- If every genuine glut would also be registered as such, the weaker
conclusion about judgment transfers to how things are. -/
theorem transfer (judge fact : A → Value) (take : A → Prop)
    (policy : Responsive judge take) (contrast : Discriminates take)
    (detect : ∀ a, Glut (fact a) → Glut (judge a)) : ¬ Everywhere fact :=
  fun all => practical judge take policy contrast (fun a => detect a (all a))

theorem one_sided (judge : A → Value) (take : A → Prop)
    (policy : Responsive judge take) (contrast : Discriminates take)
    (settled : ∀ a, Answered (judge a)) : Distinguishes judge := by
  obtain ⟨a,b,ne⟩ := (practical_iff judge).mp ⟨take,policy,contrast⟩
  have eq (v : Value) (answer : Answered v) (self : v = neg v) : v = both := by
    rcases v with ⟨p,q⟩
    cases p <;> cases q <;> simp_all [Answered,neg,both]
  by_cases h : judge a = neg (judge a)
  · exact ⟨b,fun e => ne ((eq _ (settled a) h).trans (eq _ (settled b) e).symm)⟩
  · exact ⟨a,h⟩

namespace Road

inductive Act where | go | fall | detour
  deriving DecidableEq
open Act
def judge : Act → Value
  | go => positive
  | fall => negative
  | detour => both

def take (a : Act) := judge a = positive

def Sound (judgment fact : Act → Value) := ∀ a,
  ((judgment a).yes = true → (fact a).yes = true) ∧
  ((judgment a).no = true → (fact a).no = true)

theorem road_model : Responsive judge take ∧ Discriminates take ∧
    (∀ a, Answered (judge a)) ∧ ¬ Consistent judge ∧
    Sound judge (fun _ => both) ∧ Everywhere (fun _ : Act => both) ∧
    ¬ Responsive (fun _ => both) take := by
  have split : Discriminates take := ⟨go,fall,rfl,by simp [take,judge,negative,positive]⟩
  have all : Everywhere (fun _ : Act => both) := fun _ => ⟨rfl,rfl⟩
  exact ⟨(by intro x y h; unfold take; rw [h]), split,
    (by intro a; cases a <;> simp [Answered,judge,positive,negative,both]),
    fun h => h detour ⟨rfl,rfl⟩, fun _ => ⟨fun _ => rfl,fun _ => rfl⟩, all,
    fun h => practical _ _ h split all⟩

theorem suspension : ∃ j : Act → Value, (∃ t, Responsive j t ∧ Discriminates t) ∧
    ¬ Distinguishes j := by
  let j (x : Act) := if x = go then both else neither
  refine ⟨j,(practical_iff j).mpr ⟨go,fall,by decide⟩,?_⟩
  rintro ⟨x,h⟩
  apply h
  cases x <;> rfl

end Road
end Reconstruction

end Philosophy.Arguments.Noncontradiction
end
