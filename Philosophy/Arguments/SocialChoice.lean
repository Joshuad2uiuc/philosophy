module

public import Philosophy.Arguments.SocialChoice.Readings
public import Philosophy.Arguments.SocialChoice.Comparison

/-!
# Arrow — Social choice and impossibility

An effective second ballot suffices for some delegation. A promised one-voter majority on a
designated tied pair also needs neutrality and positive responsiveness there.
-/

@[expose] public section
namespace Philosophy.Arguments.SocialChoice

namespace Revision
open Reconstruction Reconstruction.Examples Reconstruction.Examples.Candidate Reconstruction.Ranking Reconstruction.TieBreaking Comparison

inductive Sign where
  | minus | zero | plus
  deriving DecidableEq
open Sign
def flip : Sign → Sign
  | minus => plus
  | zero => zero
  | plus => minus

def score : Sign → Nat
  | minus => 0
  | zero => 1
  | plus => 2

def ballot : Sign → R
  | minus => cba
  | zero => flat
  | plus => abc

noncomputable def read (r : R) : Sign := by
  classical
  exact if r.over b c then plus else if r.over c b then minus else zero
noncomputable def table (f : S) (s : Sign) := read (f (two flat (ballot s)))

def neutral (g : Sign → Sign) := ∀ s, g (flip s) = flip (g s)
def positive (g : Sign → Sign) :=
  ∀ x y, score x < score y → 1 ≤ score (g x) → g y = plus
def may (g : Sign → Sign) := neutral g ∧ positive g
def promise (f : S) := common f ∧ may (table f)

theorem binary (g : Sign → Sign) : may g ↔ ∀ x, g x = x := by
  constructor
  · rintro ⟨n,p⟩
    have h := n zero
    change g zero = flip (g zero) at h
    have z : g zero = zero := by cases e : g zero <;> simp [e,flip] at *
    have b' := p zero plus (by decide) (by rw [z]; decide)
    have c' := n plus
    rw [b'] at c'
    intro x
    cases x
    · exact c'
    · exact z
    · exact b'
  intro h
  constructor
  · intro x
    rw [h, h]
  intro x y
  rw [h,h]
  cases x <;> cases y <;> decide

theorem read_ballot (x : Sign) : read (ballot x) = x := by
  cases x <;> simp [read,ballot,over,abc,cba,flat,tied,scored,Utility.induced,Utility.naturals]

theorem same (r s : R) : read r = read s ↔ Agree r s b c := by
  have h : ¬(r.over b c ∧ r.over c b) := fun e => asymm e.1 e.2
  have k : ¬(s.over b c ∧ s.over c b) := fun e => asymm e.1 e.2
  unfold read Agree
  split <;> split <;> grind

theorem transfer {f : S} (h : common f) (p : P) (t : tie p b c) :
    read (f p) = table f (read (p true)) := by
  apply (same _ _).mpr
  apply (first_two h).2.2
  intro i
  cases i
  · simp [two,flat,tied,Agree,over,t.1,t.2]
  exact (same _ _).mp (read_ballot _).symm

theorem residual {f : S} (h : common f) :
    promise f ↔ ∀ p, tie p b c → Agree (f p) (p true) b c := by
  constructor
  · intro k p t
    exact (same _ _).mp ((transfer h p t).trans ((binary _).mp k.2 _))
  intro k
  refine ⟨h,(binary _).mpr ?_⟩
  intro x
  exact ((same _ _).mpr (k (two flat (ballot x)) ⟨trivial,trivial⟩)).trans (read_ballot x)

theorem active {f : S} (h : promise f) : delegated f ∧ moves f b c := by
  have k : moves f b c := by
    refine ⟨two flat abc,two flat cba,⟨trivial,trivial⟩,rfl,?_⟩
    intro e
    have eq : table f plus = table f minus := (same _ _).mpr e
    rw [(binary _).mp h.2,(binary _).mp h.2] at eq
    contradiction
  exact ⟨(characterization h.1).mpr ⟨b,c,k⟩,k⟩

theorem inherited :
    (common tiered ∧ common trigger) ∧ (delegated tiered ∧ delegated trigger) :=
  ⟨⟨partition.1, trigger_test.1.1⟩,revision.1,trigger_test.1⟩

theorem tier : promise tiered ∧ table tiered zero = zero ∧ table tiered minus = minus := by
  have h : ∀ x, table tiered x = x := by
    intro x
    cases x <;> simp [table, read,ballot,tiered,refineBy,two,over,abc,cba,flat,tied,
      part,scored,Utility.induced,Utility.naturals]
  exact ⟨⟨partition.1,(binary _).mpr h⟩,h _,h _⟩

theorem activated (x : Sign) : table trigger x = if x = zero then zero else plus := by
  have h : table trigger x = read (residualOrder (ballot x)) := by
    apply (same _ _).mpr
    simp [trigger,two,flat,tied,refineBy,Agree,over]
  rw [h]
  unfold read
  rw [local_order, local_order]
  cases x <;> simp [ballot,flat,tied,abc,cba,over,scored,Utility.induced,Utility.naturals]

theorem voice :
    ¬promise trigger ∧ ¬neutral (table trigger) ∧ ¬positive (table trigger) ∧
    table trigger zero = zero ∧ table trigger minus = plus := by
  have n : ¬neutral (table trigger) := by
    intro h
    have k := h plus
    simp [flip,activated] at k
  refine ⟨fun h => n h.2.1,n,?_,activated _,activated _⟩
  intro h
  have k := h minus zero (by decide) (by rw [activated]; decide)
  simp [activated] at k

theorem original :
    (∀ f, promise f → Pareto f ∧
      (∀ p, (p false).over a b → (p true).over b a → (f p).over a b) ∧
      (∀ p q x y, (∀ i, Agree (p i) (q i) x y) → Agree (f p) (f q) x y) ∧
      (∃ x y, moves f x y) ∧ ¬directed f) ∧
    (promise tiered ∧ swing tiered ∧ ¬follows tiered ∧ matchAB tiered ∧
      ¬moves tiered a b ∧ tiered (two flat flat) ≠ flat) ∧
    (delegated trigger ∧ ¬promise trigger) ∧ (common copy ∧ ¬delegated copy) := by
  refine ⟨?_,⟨tier.1,partition.2⟩,⟨trigger_test.1,voice.1⟩,silent.2.1,revision.2.2 _ silent.1⟩
  intro f h
  have old := first_two h.1
  have d := (active h).1
  exact ⟨old.1,old.2.1,old.2.2,revision.2.1 f d,fun w => revision.2.2 f w d⟩

def second : Sign → R
  | plus => abc
  | minus => scored 2 0 1
  | zero => part

noncomputable def extend (g : Sign → Sign) : S :=
  fun p => refineBy (p false) (second (g (read (p true))))

theorem fixed (x y : Candidate) (z : Sign) :
    (second z).over x y ↔ (x = a ∧ y ≠ a) ∨
      (x = b ∧ y = c ∧ z = plus) ∨ (x = c ∧ y = b ∧ z = minus) := by
  cases x <;> cases y <;> cases z <;>
    simp [second,abc,part,scored,over,Utility.induced,Utility.naturals]

theorem realize (g : Sign → Sign) :
    common (extend g) ∧ table (extend g) = g := by
  constructor
  · refine ⟨fun _ _ _ h e => h e.1,?_⟩
    intro p q x y k
    have compare (x y : Candidate) (h : Agree (p true) (q true) x y) :
        (second (g (read (p true)))).over x y ↔ (second (g (read (q true)))).over x y := by
      rw [fixed,fixed]
      have k₁ (e : x = b) (d : y = c) : read (p true) = read (q true) := by
        subst x y
        exact (same _ _).mpr h
      have k₂ (e : x = c) (d : y = b) : read (p true) = read (q true) := by
        subst x y
        exact (same _ _).mpr h.flip
      grind
    exact refine_over (k false) ⟨compare x y (k true),compare y x (k true).flip⟩
  funext s
  have h : table (extend g) s = read (second (g (read (ballot s)))) := by
    apply (same _ _).mpr
    simp [extend,two,flat,tied,refineBy,Agree,over]
  rw [h,read_ballot]
  cases g s <;> simp [read,fixed]

def bias (x : Sign) := if x = minus then minus else plus

theorem controlled (g : Sign → Sign) (d : g minus ≠ g plus) :
    delegated (extend g) ∧ moves (extend g) b c := by
  have h := realize g
  have k : moves (extend g) b c := by
    refine ⟨two flat cba,two flat abc,⟨trivial,trivial⟩,rfl,?_⟩
    intro e
    have eq : table (extend g) minus = table (extend g) plus := (same _ _).mpr e
    rw [h.2] at eq
    exact d eq
  exact ⟨(characterization h.1).mpr ⟨b,c,k⟩,k⟩

theorem controls :
    (delegated (extend flip) ∧ moves (extend flip) b c ∧
     neutral (table (extend flip)) ∧ ¬positive (table (extend flip))) ∧
    (delegated (extend bias) ∧ moves (extend bias) b c ∧
     ¬neutral (table (extend bias)) ∧ positive (table (extend bias))) := by
  have f := controlled flip (by decide)
  have d := controlled bias (by decide)
  rw [(realize flip).2,(realize bias).2]
  refine ⟨⟨f.1,f.2,?_,?_⟩,d.1,d.2,?_,?_⟩
  · intro x
    rfl
  · intro h
    exact absurd (h zero plus (by decide) (by decide)) (by decide)
  · intro h
    exact absurd (h zero) (by decide)
  intro x y
  cases x <;> cases y <;> decide

theorem biased_swing : swing (extend bias) ∧ ¬promise (extend bias) := by
  refine ⟨⟨two flat abc,two flat cba,b,c,⟨trivial,trivial⟩,rfl,?_⟩,fun h => controls.2.2.2.1 h.2.1⟩
  simp [extend,two,read,bias,second,refineBy,over,flat,tied,abc,cba,scored,Utility.induced,
    Utility.naturals]
end Revision

end Philosophy.Arguments.SocialChoice
end
