module

public import Philosophy.Arguments.Indiscernibles.Readings
public import Philosophy.Arguments.Indiscernibles.Comparison

/-!
# Leibniz and Black — Identity of indiscernibles

Keep the finite formula requirement and restrict the equivalence with uniform witnesses to its
proved scope.
-/

@[expose] public section
namespace Philosophy.Arguments.Indiscernibles

namespace Revision
open Comparison

open Reconstruction Formula
variable {X : Type}
def covers : Formula := neg (someVar 1 (someVar 2
    (conj (rel 0 1 2) (neg (rel 0 0 2)))))
theorem meaning (m : Model X) (x : X) :
    says m covers x ↔ ∀ u v, m.pair 0 u v → m.pair 0 x v := by
  simp [says,covers,holds,setAt]

theorem shared (m : Model X) (x y z : X)
    (only : ∀ u v, m.pair 0 u v → u = x ∨ u = y)
    (common : ∀ v, m.pair 0 y v → m.pair 0 x v)
    (extra : m.pair 0 x z) (missing : ¬m.pair 0 y z) :
    witness m x y ∧ says m covers x ∧ ¬says m covers y ∧ described m x y := by
  have yes : says m covers x := by
    apply (meaning m x).mpr
    intro u v h
    rcases only u v h with rfl|rfl
    · exact h
    exact common _ h
  have no : ¬says m covers y := fun h => missing ((meaning m y).mp h x z extra)
  exact ⟨⟨rel 0 0 1,z,extra,missing⟩,yes,no,fun h => no ((h covers).mp yes)⟩

theorem from_description (m : Model X) (x y : X) (n : described m x y) :
    uniform m x y := by
  obtain ⟨a,t,k⟩ := separate m x y n
  refine ⟨index (fun _ => 0) 2 a,x,fun _ _ => ?_⟩
  unfold compares
  simp only [bind_fresh m a (fun _ => 0) 2 _ (fun _ => by decide)]
  exact ⟨t,k⟩

abbrev Item := Option (Bool × Nat)
abbrev D := Space Item
def own : Item → Bool | none => false | some i => i.1
def mark (p : Nat) : Item → Prop | none => True | some i => p ≤ i.2
def readTag (p : Nat) : D → Prop | .inl _ => False | .inr i => mark p i
def see : D → D → Prop | .inl b,.inr i => b = own i | _,_ => False
def copiesOnly : Model D := ⟨readTag,fun _ => see⟩
abbrev limit : D := .inr none
theorem special (u : D) (h : UnarySame copiesOnly limit u) : u = limit := by
  have all (p : Nat) : readTag p u := (h (test p 0)).mp trivial
  rcases u with b|(_|⟨b,n⟩)
  · exact (all 0).elim
  · rfl
  exact (Nat.not_succ_le_self n (all (n+1))).elim
theorem private_witness :
    favors witness copiesOnly ∧ favors uniform copiesOnly :=
  ⟨⟨rel 0 0 1,limit,rfl,Ne.symm Bool.false_ne_true⟩,
    ⟨rel 0 0 1,limit,fun u h => by
      rw [special u h]
      exact ⟨rfl,Ne.symm Bool.false_ne_true⟩⟩⟩

def bound : Formula → Nat
  | test n _ => n
  | rel _ _ _ => 0
  | neg a | someVar _ a => bound a
  | conj a b => max (bound a) (bound b)

def cut (n : Nat) : Model D := ⟨fun p x => p ≤ n ∧ readTag p x,fun _ => see⟩

theorem locality (n : Nat) (a : Formula) (h : bound a ≤ n) (v : Nat → D) :
    holds copiesOnly v a ↔ holds (cut n) v a := by
  induction a generalizing v with
  | test p i => exact ⟨fun k => ⟨h,k⟩,fun k => k.2⟩
  | rel => exact Iff.rfl
  | neg _ ih => exact not_congr (ih h v)
  | conj a b ih jh =>
    exact and_congr (ih (Nat.le_trans (Nat.le_max_left _ _) h) v)
      (jh (Nat.le_trans (Nat.le_max_right _ _) h) v)
  | someVar i a ih => exact exists_congr fun _ => ih h _

def reln (n : Nat) : D → D → Prop
  | .inl x,.inl y => (!x) = y
  | .inr i,.inr j => (!own i) = own j ∧ ∀ p ≤ n, mark p i ↔ mark p j
  | _,_ => False

theorem stage (n : Nat) : Match (cut n) (reln n) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (b|(_|⟨b,k⟩))
    · exact ⟨ball (!b),rfl⟩
    · exact ⟨.inr (some (true,n)),rfl,fun _ h => iff_of_true trivial h⟩
    exact ⟨.inr (some (!b,k)),rfl,fun _ _ => Iff.rfl⟩
  · rintro (b|(_|⟨b,k⟩))
    · exact ⟨ball (!b),Bool.not_not b⟩
    · exact ⟨.inr (some (true,n)),rfl,fun _ h => iff_of_true h trivial⟩
    exact ⟨.inr (some (!b,k)),Bool.not_not b,fun _ _ => Iff.rfl⟩
  · rintro p (x|i) (y|j) h <;> simp [cut,readTag,reln] at *
    exact h.2 p
  rintro p (x|i) (y|j) (u|a) (v|b) h l <;> simp [cut,reln,see] at *
  simp [h,l.1]

theorem private_case : ¬favors described copiesOnly := by
  intro d
  apply d
  intro a
  let n := bound a
  exact (locality n a (Nat.le_refl _) _).trans
    ((transport _ (stage n) a (fun _ => ball false) (fun _ => ball true) (fun _ => rfl)).trans
      (locality n a (Nat.le_refl _) _).symm)

def shift (n : Nat) : D → D
  | .inl b => .inl (!b)
  | .inr none => .inr (some (true,n))
  | .inr (some (false,k)) => .inr (some (true,if k < n then k else k+1))
  | .inr (some (true,k)) => if k = n then .inr none else
      .inr (some (false,if k < n then k else k-1))

theorem inverse (n : Nat) (x : D) : shift n (shift n x) = x := by
  rcases x with b|(_|⟨b,k⟩)
  · simp [shift]
  · simp [shift]
  cases b
  · by_cases e : k < n
    · simp [shift,e,Nat.ne_of_lt e]
    simp [shift,e,show k+1 ≠ n by omega,show ¬ k+1 < n by omega]
  rcases Nat.lt_trichotomy k n with l|rfl|g
  · simp [shift,l,Nat.ne_of_lt l]
  · simp [shift]
  simp [shift,Nat.ne_of_gt g,show ¬k < n by omega,show ¬k-1 < n by omega,
    show k-1+1 = k by omega]

theorem matched (n : Nat) (x : D) : reln n x (shift n x) := by
  rcases x with b|(_|⟨b,k⟩)
  · rfl
  · exact ⟨rfl,fun _ h => iff_of_true trivial h⟩
  cases b
  · refine ⟨rfl,fun p h => ?_⟩
    simp [mark]
    split <;> omega
  rcases Nat.lt_trichotomy k n with l|rfl|g
  · simp [shift,l,Nat.ne_of_lt l,reln,own,mark]
  · simp [shift,reln,own,mark]
  simp [shift,Nat.ne_of_gt g,show ¬k < n by omega,reln,own,mark]
  omega

theorem stage_sym (n : Nat) : symmetry (cut n) (ball false) (ball true) := by
  let r : D → D → Prop := fun a b => shift n a = b
  refine ⟨r,⟨fun x => ⟨_,rfl⟩,fun y => ⟨shift n y,inverse n y⟩,?_,?_⟩,?_,rfl⟩
  · rintro p x _ (e : shift n x = _)
    rw [←e]
    exact (stage n).mono p _ _ (matched n x)
  · rintro p x _ y _ (e : shift n x = _) (f : shift n y = _)
    rw [←e,←f]
    exact (stage n).pair p _ _ _ _ (matched n x) (matched n y)
  rintro x _ y _ (e : shift n x = _) (f : shift n y = _)
  rw [←e,←f]
  exact ⟨congrArg _,fun h => (inverse n x).symm.trans ((congrArg _ h).trans (inverse n y))⟩

theorem locality_eq (n : Nat) (a : Formula) (h : bound a ≤ n) (v : Nat → D) :
    holds (withEquality copiesOnly) v a ↔ holds (withEquality (cut n)) v a := by
  induction a generalizing v with
  | test p i => exact ⟨fun k => ⟨h,k⟩,fun k => k.2⟩
  | rel p i j => cases p <;> exact Iff.rfl
  | neg _ ih => exact not_congr (ih h v)
  | conj a b ih jh =>
    exact and_congr (ih (Nat.le_trans (Nat.le_max_left _ _) h) v)
      (jh (Nat.le_trans (Nat.le_max_right _ _) h) v)
  | someVar i a ih => exact exists_congr fun _ => ih h _

theorem counting : ¬favors described (withEquality copiesOnly) := by
  intro d
  apply d
  intro a
  let n := bound a
  obtain ⟨r,m,_,h⟩ := id_sym _ _ _ (stage_sym n)
  exact (locality_eq n a (Nat.le_refl _) _).trans
    ((transport _ m a _ _ (fun _ => h)).trans
      (locality_eq n a (Nat.le_refl _) _).symm)

theorem all_marks : favors rigid copiesOnly ∧ favors primitive copiesOnly := by
  refine ⟨?_,⟨0,limit,fun u h => ?_⟩⟩
  · rintro ⟨r,m,_,e⟩
    obtain ⟨u,h⟩ := m.forward limit
    have f := special u (fun a => transport _ m a _ _ (fun _ => h))
    subst u
    exact (Ne.symm Bool.false_ne_true) ((m.pair 0 _ _ _ _ e h).mp rfl)
  rw [special u h]
  exact ⟨rfl,Ne.symm Bool.false_ne_true⟩

theorem source (m : Model X) (x y z : X)
    (only : ∀ u v, m.pair 0 u v → u = x ∨ u = y)
    (common : ∀ v, m.pair 0 y v → m.pair 0 x v)
    (extra : m.pair 0 x z) (missing : ¬m.pair 0 y z) :
    primitive m x y ∧ uniform m x y ∧ rigid m x y := by
  obtain ⟨_,yes,no,d⟩ := shared m x y z only common extra missing
  let a := someVar 1 (conj (rel 0 1 0) (neg (index (fun _ => 1) 2 covers)))
  have equiv (v : X) : says m a v ↔ ∃ u, m.pair 0 u v ∧ ¬says m covers u := by
    simp only [says,a,holds]
    apply exists_congr
    intro u
    rw [bind_fresh m covers _ _ _ (fun _ => by decide)]
    simp [setAt]
  refine ⟨⟨0,z,?_⟩,from_description _ _ _ d,clash _ _ _ d⟩
  intro u h
  have seen : ∃ v, m.pair 0 v u := (h (someVar 1 (rel 0 1 0))).mp ⟨x,extra⟩
  obtain ⟨v,p⟩ := seen
  constructor
  · rcases only _ _ p with rfl|rfl
    · exact p
    exact common _ p
  intro q
  obtain ⟨w,k,r⟩ := (equiv z).mp ((h a).mpr ((equiv u).mpr ⟨y,q,no⟩))
  rcases only _ _ k with rfl|rfl
  · exact r yes
  exact missing k

theorem finite_return (m : Model X) (x y : X) (l : List X) (h : ∀ u, u ∈ l) :
    uniform m x y ↔ described m x y := uniform_test _ l h _ _

theorem panel : ¬ described spheres false true ∧ ¬ external described ∧
    favors described studio ∧ ¬ favors described twins ∧ ¬ favors described copies ∧
    favors described count ∧ favors described seen ∧ receives described := third

theorem rival (b : Formula) (h : says copiesOnly b limit) :
    ∃ u, says copiesOnly b u ∧ see (ball true) u ∧ ¬UnarySame copiesOnly limit u := by
  let n := bound b
  let u : D := .inr (some (true,n))
  have rel : reln n limit u := matched n limit
  have e := (locality n b (Nat.le_refl _) (fun _ => limit)).trans
    ((transport _ (stage n) b _ _ (fun _ => rel)).trans
      (locality n b (Nat.le_refl _) (fun _ => u)).symm)
  exact ⟨u,e.mp h,rfl,fun q => by have f := special u q; simp [u,limit] at f⟩
end Revision

end Philosophy.Arguments.Indiscernibles
end
