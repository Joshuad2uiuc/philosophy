module

public import Philosophy.Arguments.Indiscernibles.Reconstruction

/-!
# Leibniz and Black — Identity of indiscernibles

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Indiscernibles

/-!
## Alternative premises

Does agreement on every unary description require a swap fixing every other object?
-/

namespace Alternatives
open Reconstruction
-- A corner's first bit is its checkerboard color. Its second indexes that color's pair.
abbrev Corner := Bool × Bool
def A : Corner := (false,false)
def B : Corner := (true,false)
def C : Corner := (false,true)
def turn (x : Corner) : Corner := (!x.1, if x.1 then !x.2 else x.2)
def exchange (x : Corner) : Corner := if x.2 then x else (!x.1,x.2)
def square (diag : Bool) : Model Corner where
  mono _ _ := True
  pair k x y := if k = 1 ∧ diag = true then x.1 = y.1 ∧ x.2 ≠ y.2 else x.1 ≠ y.1

theorem rotation (diag : Bool) : Match (square diag) (fun x y => turn x = y) := by
  refine ⟨fun x => ⟨turn x,rfl⟩, ?_, fun _ _ _ _ => Iff.rfl, ?_⟩
  · rintro ⟨x,y⟩
    exact ⟨(!x, if x then y else !y), by cases x <;> cases y <;> rfl⟩
  · rintro k ⟨x,s⟩ _ ⟨y,t⟩ _ rfl rfl
    cases x <;> cases y <;> simp [turn,square] <;> grind

theorem adjacent (d : Bool) :
    UnarySame (square d) A B ∧ Weak (square d) A B ∧
    ¬ Match (square d) (fun x y => exchange x = y) := by
  refine ⟨fun a => transport _ (rotation d) a _ _ (fun _ => rfl), ?_, ?_⟩
  · exact ⟨0, fun _ h => h rfl, fun _ _ h => Ne.symm h, Bool.false_ne_true⟩
  · intro h
    have bad := (h.pair 0 A B C C rfl rfl).mpr (Ne.symm Bool.false_ne_true)
    exact bad rfl

theorem opposites :
    A ≠ C ∧ Substitutable (square false) A C ∧
    UnarySame (square true) A C ∧ Weak (square true) A C ∧
    ¬Substitutable (square true) A C := by
  have w : Weak (square true) A C :=
    ⟨1, fun _ h => h.2 rfl, fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩, rfl, Bool.false_ne_true⟩
  refine ⟨(weak_distinction _ _ _ w).1, ?_, ?_, w, (weak_distinction _ _ _ w).2⟩
  · apply (profiles _ _ _).mpr
    simp [ProfileSame, square, A, C]
  · intro a
    exact (adjacent true).1 a |>.trans
      (transport _ (rotation true) a (fun _ => B) (fun _ => C) (fun _ => rfl))
end Alternatives

/-!
## Boundary case

Can a relation distinguish a pair even when every primitive distance test misses it?
-/

namespace Boundary
open Reconstruction
open Formula
variable {X : Type}

def pairAt (m : Model X) (f : Formula) (x y : X) :=
  holds m (setAt (fun _ => y) 0 x) f

def witnesses (m : Model X) (f : Formula) :=
  (∀ z, ¬ pairAt m f z z) ∧ (∀ u v, pairAt m f u v → pairAt m f v u)
def described (m : Model X) (x y : X) :=
  ∃ f, witnesses m f ∧ pairAt m f x y

-- The connective means disagreement of the two tests.
def differs (p q : Formula) :=
  neg (conj (neg (conj p (neg q))) (neg (conj q (neg p))))

theorem differs_meaning (m : Model X) (v : Nat → X) (p q : Formula) :
    holds m v (differs p q) ↔ ¬ (holds m v p ↔ holds m v q) := by
  simp only [differs,holds]
  classical
  by_cases a : holds m v p <;> by_cases b : holds m v q <;> simp [a,b]

inductive Side where | single | left | right
open Side
def question (side : Side) (p i : Nat) :=
  match side with
  | single => test p i
  | left => rel p i 2
  | right => rel p 2 i
def property (m : Model X) (side : Side) (p : Nat) (x z : X) :=
  match side with
  | single => m.mono p x
  | left => m.pair p x z
  | right => m.pair p z x

def probe (side : Side) (p : Nat) :=
  someVar 2 (differs (question side p 0) (question side p 1))

theorem probe_meaning (m : Model X) (s : Side) (p : Nat) (x y : X) :
    pairAt m (probe s p) x y ↔ ∃ z, ¬ (property m s p x z ↔ property m s p y z) := by
  unfold pairAt probe
  simp only [holds]
  apply exists_congr
  intro z
  rw [differs_meaning]
  cases s <;> exact Iff.rfl

theorem admissible (m : Model X) (s : Side) (p : Nat) :
    witnesses m (probe s p) := by
  constructor
  · intro z h
    obtain ⟨_,bad⟩ := (probe_meaning ..).mp h
    exact bad Iff.rfl
  · intro u v h
    obtain ⟨z,bad⟩ := (probe_meaning ..).mp h
    exact (probe_meaning ..).mpr ⟨z,fun e => bad e.symm⟩

theorem boundary (m : Model X) (x y : X) :
    described m x y ↔ ¬ Substitutable m x y := by
  constructor
  · rintro ⟨f,⟨ir,_⟩,h⟩ sub
    exact ir y ((sub f (fun _ => y) 0).mp h)
  · intro fail
    apply Classical.byContradiction
    intro none
    have same (s : Side) (p : Nat) (z : X) : property m s p x z ↔ property m s p y z := by
      apply Classical.byContradiction
      intro diff
      exact none ⟨_,admissible m s p,(probe_meaning ..).mpr ⟨z,diff⟩⟩
    exact fail ((profiles ..).mpr ⟨fun p => same single p x, same left, same right⟩)
def cycle (n : Nat) [NeZero n] : Model (Fin n) where
  mono _ _ := True
  pair _ x y := x+1 = y ∨ y+1 = x

theorem pentagon :
    UnarySame (cycle 5) 0 2 ∧ ¬ Weak (cycle 5) 0 2 ∧
    pairAt (cycle 5) (probe left 0) 0 2 ∧ described (cycle 5) 0 2 := by
  have rot : Match (cycle 5) (fun x y => x + 2 = y) := by
    refine ⟨fun x => ⟨_,rfl⟩,?_,fun _ _ _ _ => Iff.rfl,?_⟩
    · exact (by decide : ∀ y : Fin 5, ∃ x, x+2 = y)
    · intro p
      simp only [cycle]
      decide
  have h : pairAt (cycle 5) (probe left 0) 0 2 :=
    (probe_meaning ..).mpr ⟨4, by unfold property cycle; decide⟩
  refine ⟨fun a => transport _ rot a _ _ (fun _ => rfl),?_,h,_,admissible _ _ _,h⟩
  rintro ⟨_,_,_,hit⟩
  exact (by decide : ¬ ((0 : Fin 5)+1 = 2 ∨ (2 : Fin 5)+1 = 0)) hit

theorem square :
    Substitutable (cycle 4) 0 2 ∧ ¬ described (cycle 4) 0 2 := by
  have h : Substitutable (cycle 4) 0 2 := by
    apply (profiles ..).mpr
    exact ⟨fun _ => Iff.rfl,fun _ => by simp only [cycle]; decide, fun _ => by simp only [cycle]; decide⟩
  exact ⟨h,fun yes => (boundary ..).mp yes h⟩

theorem original :
    (UnarySame spheres false true ∧ described spheres false true) ∧
    ¬ described erased false true :=
  ⟨⟨black.1,(boundary ..).mpr (weak_distinction _ _ _ relational_repair.2.2).2⟩,
    fun h => (boundary ..).mp h erase_distance.1⟩
-- If unary descriptions coincide, the separating probe may be chosen
-- entirely from binary primitives. The reverse direction works without it.
theorem anonymous (m : Model X) (x y : X) (same : UnarySame m x y) :
    described m x y ↔ ∃ p, pairAt m (probe left p) x y ∨ pairAt m (probe right p) x y := by
  constructor
  · intro desc
    apply Classical.byContradiction
    intro none
    apply (boundary ..).mp desc
    apply (profiles ..).mpr
    refine ⟨fun p => same (.test p 0), ?_, ?_⟩
    · intro p z
      apply Classical.byContradiction
      exact fun h => none ⟨p,Or.inl ((probe_meaning ..).mpr ⟨z,h⟩)⟩
    · intro p z
      apply Classical.byContradiction
      exact fun h => none ⟨p,Or.inr ((probe_meaning ..).mpr ⟨z,h⟩)⟩
  · rintro ⟨p,h|h⟩
    · exact ⟨_,admissible _ _ _,h⟩
    · exact ⟨_,admissible _ _ _,h⟩
end Boundary

/-!
## Related arguments

Can an anonymous report of arriving at iron after travelling two miles establish a second
sphere?
-/

namespace Exchange

open Reconstruction
variable {X : Type}

-- Each move is a path of the specified length. A report retains only
-- the current endpoint. No instruction compares it with a stored object.
inductive Report where
  | iron
  | neg (a : Report)
  | both (a b : Report)
  | go (a : Report)

def readAt (m : Model X) (x : X) : Report → Prop
  | .iron => m.mono 0 x
  | .neg a => ¬ readAt m x a
  | .both a b => readAt m x a ∧ readAt m x b
  | .go a => ∃ y, m.pair 0 x y ∧ readAt m y a

def loop : Model Unit := ⟨fun _ _ => True,fun _ _ _ => True⟩

theorem journey (m : Model X) (iron : ∀ x, m.mono 0 x)
    (move : ∀ x, ∃ y, m.pair 0 x y) (a : Report) (x : X) :
    readAt m x a ↔ readAt loop () a := by
  induction a generalizing x with
  | iron => exact iff_true_intro (iron x)
  | neg _ ih => exact not_congr (ih x)
  | both _ _ ih jh => exact and_congr (ih x) (jh x)
  | go _ ih =>
    constructor
    · rintro ⟨y,_,e⟩
      exact ⟨(),trivial,(ih y).mp e⟩
    · rintro ⟨_,_,e⟩
      obtain ⟨y,h⟩ := move x
      exact ⟨y,h,(ih y).mpr e⟩

theorem fork :
    (∀ x a, readAt spheres x a ↔ readAt loop () a) ∧
    (∀ x, ¬ holds spheres (fun _ => x) (.rel 0 0 0)) ∧
    holds loop (fun _ => ()) (.rel 0 0 0) ∧
    UnarySame spheres false true ∧ Weak spheres false true ∧ ¬ Weak loop () () := by
  refine ⟨fun x a => journey _ (fun _ => trivial) ?_ a x,?_,trivial,
    relational_repair.2.1,relational_repair.2.2,fun h => (weak_distinction _ _ _ h).1 rfl⟩
  · intro y
    exact ⟨!y,by cases y <;> rfl⟩
  · intro x
    cases x <;> exact (show 0 ≠ 2 by decide)

def descend {Y : Type} (r : X → X → Prop) (q : X → Y) (a b : Y) :=
  ∃ x y, q x = a ∧ q y = b ∧ r x y

theorem projection {Y : Type} (r : X → X → Prop) (q : X → Y) :
    (∀ a, ¬ descend r q a a) ↔ ∀ x y, r x y → q x ≠ q y := by
  constructor
  · exact fun no x y e eq => no _ ⟨x,y,rfl,eq.symm,e⟩
  · rintro h _ ⟨x,y,l,k,e⟩
    exact h _ _ e (l.trans k.symm)

def least (paths : X → X → Nat → Prop) : Model X :=
  ⟨fun _ _ => True, fun _ x y => paths x y 2 ∧ ∀ n, paths x y n → 2 ≤ n⟩

theorem minimum (paths : X → X → Nat → Prop)
    (still : ∀ z, paths z z 0) (symm : ∀ x y n, paths x y n → paths y x n)
    (x y : X) (two : paths x y 2) (low : ∀ n, paths x y n → 2 ≤ n) :
    Weak (least paths) x y ∧ x ≠ y := by
  have h : Weak (least paths) x y :=
    ⟨0,fun z e => Nat.not_succ_le_zero 1 (e.2 0 (still z)),
     fun a b e => ⟨symm _ _ _ e.1,fun n p => e.2 n (symm _ _ _ p)⟩,two,low⟩
  exact ⟨h,(weak_distinction _ _ _ h).1⟩

theorem long_way :
    descend (spheres.pair 0) (fun _ => ()) () () ∧
    (let paths := fun (_ _ : Unit) (n : Nat) => n = 0 ∨ n = 2
     paths () () 2 ∧ ¬ (least paths).pair 0 () ()) :=
  ⟨⟨false,true,rfl,rfl,rfl⟩,Or.inr rfl,fun e => Nat.not_succ_le_zero 1 (e.2 0 (Or.inl rfl))⟩

def mixed : Model (Option Bool) :=
  ⟨fun _ _ => True,fun _ x y => x.map Bool.not = y⟩

theorem local_loop :
    (∀ x a, readAt mixed x a ↔ readAt loop () a) ∧
    UnarySame mixed (some false) (some true) ∧
    mixed.pair 0 (some false) (some true) ∧
    ¬ Weak mixed (some false) (some true) ∧
    ¬ Substitutable mixed (some false) (some true) := by
  have s : Match mixed (fun x y => x.map Bool.not = y) := by
    refine ⟨fun x => ⟨_,rfl⟩,fun y => ⟨y.map Bool.not,by cases y <;> simp⟩,fun _ _ _ _ => Iff.rfl,?_⟩
    rintro _ x _ u _ rfl rfl
    cases x <;> cases u <;> simp [mixed]
  refine ⟨fun x a => journey _ (fun _ => trivial) (fun _ => ⟨_,rfl⟩) a x,
    fun f => transport _ s f _ _ (fun _ => rfl),rfl,fun ⟨_,ir,_⟩ => ir none rfl,?_⟩
  intro sub
  have e := (((profiles _ _ _).mp sub).2.1 0 (some true)).mp rfl
  cases e

open Formula
def clean := conj (rel 0 0 1) (conj (neg (rel 0 0 0)) (neg (rel 0 1 1)))
def useAt (m : Model X) (a : Formula) (x y : X) :=
  holds m (setAt (fun _ => y) 0 x) a

theorem repaired (m : Model X) (s : ∀ x y, m.pair 0 x y → m.pair 0 y x) :
    (∀ x, ¬ useAt m clean x x) ∧
    (∀ x y, useAt m clean x y → useAt m clean y x) ∧
    (∀ x y, m.pair 0 x y → UnarySame m x y → ¬ m.pair 0 x x →
      useAt m clean x y ∧ x ≠ y ∧ ¬ Substitutable m x y) := by
  have value (x y : X) : useAt m clean x y ↔
      m.pair 0 x y ∧ ¬ m.pair 0 x x ∧ ¬ m.pair 0 y y := by
    simp [useAt,clean,holds,setAt]
  refine ⟨fun x h => ((value x x).mp h).2.1 ((value x x).mp h).1,?_,?_⟩
  · intro x y h
    obtain ⟨a,b,c⟩ := (value _ _).mp h
    exact (value _ _).mpr ⟨s x y a,c,b⟩
  · intro x y p u n
    have ny : ¬ m.pair 0 y y := fun h => n ((u (.rel 0 0 0)).mpr h)
    exact ⟨(value _ _).mpr ⟨p,n,ny⟩,fun eq => ny (eq ▸ p),
      fun sub => ny ((((profiles _ _ _).mp sub).2.1 0 y).mp p)⟩

theorem return_to_black :
    useAt mixed clean (some false) (some true) ∧
    ¬ useAt loop clean () () ∧
    (∀ x y, useAt spheres clean x y ↔ (least (fun a b n => miles a b = n)).pair 0 x y) ∧
    UnarySame spheres false true ∧ ¬ Substitutable spheres false true := by
  refine ⟨by simp [useAt,clean,holds,setAt,mixed],
    fun h => h.2.1 trivial,?_,black.1,fun h => Bool.false_ne_true (relational_repair.1 _ _ h)⟩
  intro x y
  cases x <;> cases y <;> simp [useAt,clean,holds,setAt,spheres,miles,least]

end Exchange

end Philosophy.Arguments.Indiscernibles
end
