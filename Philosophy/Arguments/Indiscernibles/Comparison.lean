module

public import Philosophy.Arguments.Indiscernibles.Reconstruction

/-!
# Leibniz and Black — Identity of indiscernibles

A witness favoring a sphere need not underwrite any anonymous description that holds of just
that sphere.
-/

@[expose] public section
namespace Philosophy.Arguments.Indiscernibles

namespace Comparison
open Reconstruction
variable {X : Type} (m : Model X)

-- Reserve variable zero for the object and one for the witness.
-- Binders are assigned fresh indices above the live variables.
def index (f : Nat → Nat) (n : Nat) : Formula → Formula
  | .test p i => .test p (f i)
  | .rel p i j => .rel p (f i) (f j)
  | .neg a => .neg (index f n a)
  | .conj a b => .conj (index f n a) (index f n b)
  | .someVar i a => .someVar n (index (setAt f i n) (n+1) a)

theorem bind_fresh (a : Formula) (f : Nat → Nat) (n : Nat) (v : Nat → X)
    (fresh : ∀ i, f i < n) :
    holds m v (index f n a) ↔ holds m (fun i => v (f i)) a := by
  induction a generalizing f n v with
  | test | rel => exact Iff.rfl
  | neg _ ih => exact not_congr (ih f n v fresh)
  | conj _ _ h k => exact and_congr (h f n v fresh) (k f n v fresh)
  | someVar i a ih =>
    simp only [index,holds]
    apply exists_congr
    intro x
    rw [ih]
    · have e : (fun j => setAt v n x (setAt f i n j)) = setAt (fun j => v (f j)) i x := by
        funext j
        by_cases h : j = i
        · simp [setAt,h]
        simp [setAt,h,Nat.ne_of_lt (fresh j)]
      rw [e]
    intro j
    unfold setAt
    split
    · omega
    exact Nat.lt_succ_of_lt (fresh j)

def says (a : Formula) (x : X) := holds m (fun _ => x) a
def isolates (a : Formula) (z : X) := ∀ x, says m a x ↔ UnarySame m z x

theorem separate (z x : X) (h : ¬ UnarySame m z x) :
    ∃ a, says m a z ∧ ¬ says m a x := by
  apply Classical.byContradiction
  intro no
  apply h
  intro a
  exact ⟨fun p => Classical.byContradiction fun n => no ⟨a,p,n⟩,
    fun p => Classical.byContradiction fun n => no ⟨.neg a,n,fun y => y p⟩⟩

theorem approx (z : X) (xs : List X) :
    ∃ a, says m a z ∧ ∀ x ∈ xs, says m a x → UnarySame m z x := by
  induction xs with
  | nil =>
    exact ⟨.neg (.conj (.test 0 0) (.neg (.test 0 0))),fun k => k.2 k.1,by simp⟩
  | cons y ys ih =>
    obtain ⟨a,h,u⟩ := ih
    by_cases t : UnarySame m z y
    · refine ⟨a,h,?_⟩
      intro x k p
      rcases List.mem_cons.mp k with rfl | k
      · exact t
      exact u x k p
    obtain ⟨b,q,n⟩ := separate m z y t
    refine ⟨.conj a b,⟨h,q⟩,?_⟩
    intro x k p
    rcases List.mem_cons.mp k with rfl | k
    · exact (n p.2).elim
    exact u x k p.1

theorem isolate (z : X) (xs : List X) (all : ∀ x, x ∈ xs) :
    ∃ a, isolates m a z := by
  obtain ⟨a,p,h⟩ := approx m z xs
  exact ⟨a,fun x => ⟨h x (all x),fun k => (k a).mp p⟩⟩
def compares (a : Formula) (x z : X) := holds m (setAt (fun _ => x) 1 z) a
def uniform (x y : X) := ∃ a z, ∀ u, UnarySame m z u →
  compares m a x u ∧ ¬ compares m a y u

theorem ask (b a : Formula) (x : X) :
    says m (.someVar 1 (.conj (index (fun _ => 1) 2 b) a)) x ↔
      ∃ u, says m b u ∧ compares m a x u := by
  unfold says compares
  simp only [holds]
  apply exists_congr
  intro u
  rw [bind_fresh m b _ _ _ (fun _ => by decide)]
  simp [setAt]

theorem uniform_test (xs : List X) (all : ∀ x, x ∈ xs) (x y : X) :
    uniform m x y ↔ ¬ UnarySame m x y := by
  constructor
  · rintro ⟨a,z,h⟩ same
    obtain ⟨b,k⟩ := isolate m z xs all
    have self : UnarySame m z z := fun _ => Iff.rfl
    obtain ⟨u,t,f⟩ := (ask m b a y).mp ((same _).mp
      ((ask m b a x).mpr ⟨z,(k z).mpr self,(h z self).1⟩))
    exact (h u ((k u).mp t)).2 f
  intro ne
  obtain ⟨a,t,n⟩ := separate m x y ne
  refine ⟨index (fun _ => 0) 2 a,x,fun u _ => ?_⟩
  unfold compares
  simp only [bind_fresh m a (fun _ => 0) 2 _ (fun _ => by decide)]
  exact ⟨t,n⟩
def witness (x y : X) := ∃ a z, compares m a x z ∧ ¬ compares m a y z
def symmetry (x y : X) := ∃ r, Match m r ∧
  (∀ u v a b, r u v → r a b → (u = a ↔ v = b)) ∧ r x y
def rigid (x y : X) := ¬ symmetry m x y
def described (x y : X) := ¬ UnarySame m x y

theorem clash (x y : X) : described m x y → rigid m x y := by
  rintro n ⟨r,h,_,k⟩
  exact n (fun a => transport m h a _ _ (fun _ => k))

theorem id_sym (x y : X) : symmetry m x y → symmetry (withEquality m) x y := by
  rintro ⟨r,h,e,k⟩
  exact ⟨r,preserve_equality m r h e,e,k⟩

abbrev Rule := {D : Type} → Model D → D → D → Prop
def receives (r : Rule) := ∀ {D : Type} (n : Model D) (xs : List D), (∀ x, x ∈ xs) →
  ∀ x y, uniform n x y → r n x y

abbrev Space (O : Type) := Sum Bool O
abbrev ball {O : Type} (b : Bool) : Space O := .inl b
def looks {O : Type} (f : O → Bool) (p q : Space O) : Prop :=
  ∃ o, p = .inr o ∧ q = .inl (f o)
def sight {O : Type} (f : O → Bool) (tag : O → Prop) : Model (Space O) where
  mono n x := ∃ o, x = .inr o ∧ (n = 0 ∨ tag o)
  pair _ := looks f
def unmarked {O : Type} (f : O → Bool) := sight f (fun _ => False)
def studio := unmarked (fun _ : Unit => false)
def twins := unmarked (id : Bool → Bool)
def seen := sight (id : Bool → Bool) (fun b => b = false)
def copies := unmarked (fun p : Option Bool => p = some true)
def count := withEquality copies
def favors {O : Type} (r : Rule) (p : Model (Space O)) := r p (ball false) (ball true)

-- The original observers are an empty type. A witness required to be an
-- observer cannot be drawn from the enlarged domain.
def external (r : Rule) := ∃ _ : Empty, r spheres false true

theorem sight_witness {O : Type} (f : O → Bool) (tag : O → Prop) (o : O) (h : f o = false) :
    favors witness (sight f tag) := by
  refine ⟨.rel 1 1 0,.inr o,?_,?_⟩ <;>
    simp [compares,holds,setAt,sight,looks,h]

theorem first : witness spheres false true ∧ ¬ external witness ∧
    favors witness studio ∧ favors witness twins ∧ favors witness copies ∧
    favors witness count ∧ favors witness seen ∧ receives witness := by
  refine ⟨⟨.rel 0 0 1,true,rfl,(by decide : (0:Nat) ≠ 2)⟩,(by rintro ⟨x,_⟩; cases x),
    sight_witness _ _ () rfl,sight_witness _ _ false rfl,sight_witness _ _ none rfl,?_,
    sight_witness _ _ false rfl,?_⟩
  · refine ⟨.rel 1 1 0,.inr none,?_,?_⟩ <;>
      simp [compares,holds,setAt,count,withEquality,copies,looks,sight,unmarked]
  rintro D n _ _ x y ⟨a,z,h⟩
  exact ⟨a,z,h z (fun _ => Iff.rfl)⟩
def flip : Space Bool → Space Bool
  | .inl b => .inl (!b)
  | .inr b => .inr (!b)

theorem twin_swap : symmetry twins (ball false) (ball true) := by
  have inv : ∀ v, flip (flip v) = v := by intro v; cases v <;> simp [flip]
  refine ⟨fun x y => flip x = y,⟨fun x => ⟨_,rfl⟩,fun y => ⟨_,inv y⟩,?_,?_⟩,?_,rfl⟩
  · rintro n x _ rfl
    cases x <;> simp [twins,unmarked,sight,flip]
  · rintro n x _ u _ rfl rfl
    cases x <;> cases u <;> simp [twins,unmarked,sight,looks,flip]
    grind
  rintro x _ u _ rfl rfl
  exact ⟨congrArg _,fun e => (inv x).symm.trans ((congrArg _ e).trans (inv u))⟩

theorem lone : favors described studio := by
  intro h
  have t := h (.someVar 1 (.rel 1 1 0))
  simp [holds,setAt,studio,unmarked,sight,looks] at t

theorem label : favors described seen := by
  intro h
  have t := h (.someVar 1 (.conj (.test 1 1) (.rel 1 1 0)))
  simp [holds,setAt,seen,sight,looks] at t

-- Two observers of the same object satisfying a further binary test.
def testTwo (p : Formula) := Formula.someVar 1 (.someVar 2
  (.conj (.rel 1 1 0) (.conj (.rel 1 2 0) p)))

theorem twins_of (p : Formula) (q : Model (Space (Option Bool))) (b : Bool)
    (obs : q.pair 1 = copies.pair 1) :
    says q (testTwo p) (ball b) ↔ ∃ i j : Option Bool,
      (decide (i = some true)) = b ∧ (decide (j = some true)) = b ∧
      holds q (setAt (setAt (fun _ => ball b) 1 (.inr i)) 2 (.inr j)) p := by
  simp [says,testTwo,holds,setAt,obs,copies,unmarked,sight,looks]
  grind

theorem counted : favors described count := by
  intro h
  let p := Formula.neg (.rel 0 1 2)
  have t : says count (testTwo p) (ball false) :=
    (twins_of p count false rfl).mpr ⟨none,some false,rfl,rfl,by
      simp [p,holds,setAt,count,withEquality]⟩
  obtain ⟨i,j,a,b,n⟩ := (twins_of p count true rfl).mp ((h _).mp t)
  simp [p,holds,setAt,count,withEquality] at a b n
  exact n (a.trans b.symm)

theorem second : ¬ rigid spheres false true ∧ ¬ external rigid ∧
    favors rigid studio ∧ ¬ favors rigid twins ∧ favors rigid copies ∧
    favors rigid count ∧ favors rigid seen ∧ receives rigid := by
  refine ⟨fun n => n ⟨_,swap_match,?_,rfl⟩,(by rintro ⟨x,_⟩; cases x),
    clash _ _ _ lone,fun n => n twin_swap,
    fun t => clash _ _ _ counted (id_sym _ _ _ t),clash _ _ _ counted,clash _ _ _ label,?_⟩
  · rintro x _ u _ rfl rfl
    simp
  exact fun n xs f a b k => clash n a b ((uniform_test n xs f a b).mp k)
def exchange {O : Type} (f : O → Bool) : Space O → Space O → Prop
  | .inl b, .inl c => (!b) = c
  | .inr i, .inr j => (!f i) = f j
  | _,_ => False

theorem copies_lost {O : Type} (f : O → Bool) (onto : ∀ b, ∃ o, f o = b) :
    UnarySame (unmarked f) (ball false) (ball true) := by
  have mat : Match (unmarked f) (exchange f) := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro (b|i)
      · exact ⟨.inl (!b),rfl⟩
      obtain ⟨j,e⟩ := onto (!f i)
      exact ⟨.inr j,e.symm⟩
    · rintro (b|i)
      · exact ⟨.inl (!b),Bool.not_not _⟩
      obtain ⟨j,e⟩ := onto (!f i)
      exact ⟨.inr j,by simp [exchange,e]⟩
    · rintro n (x|i) (y|j) h <;> simp_all [exchange,unmarked,sight]
    rintro n (x|i) (y|j) (a|p) (b|q) h k <;>
      simp_all [exchange,unmarked,sight,looks] <;> grind
  exact fun a => transport _ mat a _ _ (fun _ => rfl)

theorem third : ¬ described spheres false true ∧ ¬ external described ∧
    favors described studio ∧ ¬ favors described twins ∧ ¬ favors described copies ∧
    favors described count ∧ favors described seen ∧ receives described := by
  refine ⟨fun h => h black.1,(by rintro ⟨x,_⟩; cases x),lone,
    fun h => clash _ _ _ h twin_swap,fun h => h (copies_lost _ ?_),counted,label,?_⟩
  · intro b; cases b
    · exact ⟨none,rfl⟩
    exact ⟨some true,rfl⟩
  exact fun n xs f a b k => (uniform_test n xs f a b).mp k

def apart (i j : Option Bool) :=
  (i = none ∧ j = some false) ∨ (j = none ∧ i = some false)
def spaced : Model (Space (Option Bool)) where
  mono := copies.mono
  pair
    | 0 => fun u v => ∃ i j, u = .inr i ∧ v = .inr j ∧ apart i j
    | _+1 => copies.pair 1

theorem separation :
    (∀ x, ¬ spaced.pair 0 x x) ∧ (∀ x y, spaced.pair 0 x y → spaced.pair 0 y x) ∧
    favors described spaced ∧ ¬ favors described copies := by
  have ir : ∀ x, ¬ spaced.pair 0 x x := by
    rintro _ ⟨i,j,rfl,e,h⟩
    cases e
    rcases h with ⟨rfl,u⟩|⟨rfl,u⟩ <;> cases u
  refine ⟨ir,?_,?_,third.2.2.2.2.1⟩
  · rintro _ _ ⟨i,j,rfl,rfl,h⟩
    exact ⟨j,i,rfl,rfl,Or.symm h⟩
  intro h
  let p := Formula.rel 0 1 2
  have t : says spaced (testTwo p) (ball false) :=
    (twins_of p spaced false rfl).mpr ⟨none,some false,rfl,rfl,none,some false,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨i,j,a,b,n⟩ := (twins_of p spaced true rfl).mp ((h _).mp t)
  simp at a b
  have e := a.trans b.symm
  rw [← e] at n
  exact ir (.inr i) n
-- Isolating the entire class is sufficient. It also suffices to
-- exclude just the witnesses that would give an opposing answer.
theorem finite_opposition (x y z : X) (a : Formula)
    (favorsX : compares m a x z) (opponents : List X)
    (covers : ∀ u, compares m a y u → u ∈ opponents)
    (none : ∀ u, UnarySame m z u → ¬ compares m a y u) :
    described m x y := by
  obtain ⟨b,t,h⟩ := approx m z opponents
  intro same
  obtain ⟨u,k,v⟩ := (ask m b a y).mp
    ((same _).mp ((ask m b a x).mpr ⟨z,t,favorsX⟩))
  exact none u (h u (covers u v) k) v

def primitive (x y : X) := ∃ n z, ∀ u, UnarySame m z u →
  m.pair n x u ∧ ¬ m.pair n y u
def colored : Model Bool := ⟨fun _ x => x = false,fun _ _ _ => False⟩
theorem limited_converse :
    described colored false true ∧ uniform colored false true ∧ ¬ primitive colored false true := by
  have p : described colored false true :=
    fun h => Bool.false_ne_true ((h (.test 0 0)).mp rfl).symm
  refine ⟨p,(uniform_test colored [false,true] (by intro b; cases b <;> simp) _ _).mpr p,?_⟩
  rintro ⟨_,z,h⟩
  exact (h z (fun _ => Iff.rfl)).1
end Comparison

end Philosophy.Arguments.Indiscernibles
end
