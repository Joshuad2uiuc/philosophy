module

public import Philosophy.Arguments.Incompleteness.Reconstruction

/-!
# Gödel — Incompleteness

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Incompleteness

/-!
## Alternative premises

Does preventing both a proof and its opposite require proving a consistency sentence?
-/

namespace Alternatives
open Reconstruction Reconstruction.Tests
variable {S : Type} {T : System S}
def Ban (T : System S) (a : S) := T.Entails (T.box (T.neg a)) (T.neg (T.box a))
def External (T : System S) := ∀ a, T.proves (T.box (T.neg a)) → ¬ T.proves (T.box a)

theorem external_only :
    External Stages.logic ∧ ¬ Stages.logic.proves Stages.logic.con := by
  have h := Stages.compatible.2.2.2.2.2
  exact ⟨fun a hn ha => Stages.consistent (Stages.logic.mp (h.1 _ hn) (h.1 _ ha)), h.2.2.1⟩

theorem one_instance (n : T.H1) : Ban T T.bottom ↔ T.proves T.con :=
  ⟨fun b => T.mp b (n _ (T.identity T.bottom)), fun p => System.lift p _⟩

theorem scheme (n : T.H1) (d : T.H2) : (∀ a, Ban T a) ↔ Ban T T.bottom := by
  refine ⟨fun h => h _, fun b a => ?_⟩
  have c := (one_instance n).mp b
  have w : T.Entails (T.box a) (T.imp (T.box T.bottom) T.bottom) :=
    System.lift c _
  exact System.compose (d a T.bottom) (T.mp (T.s _ _ _) w)

theorem without_distribution :
    (theory disjunctive).H1 ∧ ¬ (theory disjunctive).H2 ∧
    Ban (theory disjunctive) (theory disjunctive).bottom ∧
    ¬ ∀ a, Ban (theory disjunctive) a := by
  refine ⟨omit_h2.1, omit_h2.2.1, (one_instance omit_h2.1).mpr omit_h2.2.2.2.2, ?_⟩
  exact fun h => h (fun w => w = false) true
    (Or.inl (fun e => Bool.noConfusion e)) (Or.inr ⟨rfl,rfl⟩)

theorem swapped_passes : ∀ a, Ban (theory swapped) a :=
  (scheme omit_h3.1 omit_h3.2.1).mpr ((one_instance omit_h3.1).mpr omit_h3.2.2.2.2.2)
end Alternatives

/-!
## Boundary case

Can split majorities defeat the consistency argument even if the vote respects negation?
-/

namespace Boundary
open Reconstruction
variable {S : Type} {T : System S} {g : S}

def MonoRule (t : System S) :=
  ∀ a b, t.Entails a b → t.Entails (t.box a) (t.box b)
def NegRule (t : System S) :=
  ∀ a, t.Entails (t.box (t.neg a)) (t.imp (t.box a) (t.box t.bottom))
def Replace (t : System S) :=
  ∀ a b, t.Equiv a b → t.Entails (t.box a) (t.box b)

theorem restricted (h1 : T.H1) (eq : Replace T) (neg : NegRule T)
    (local3 : T.Entails (T.box g) (T.box (T.box g))) (d : T.Fixed g T.bottom) :
    T.Entails T.con g ∧ (¬ T.proves T.con ↔ T.Consistent) := by
  have bridge : T.Entails (T.box g) (T.box T.bottom) :=
    System.apply_at (System.compose (eq _ _ d) (neg (T.box g))) local3
  have move : T.Entails T.con g :=
    System.compose (System.precompose bridge T.bottom) d.2
  exact ⟨move,fun n bad => n (T.mp (T.absurd _) bad),
    fun c h => first_half h1 c d (T.mp move h)⟩

theorem earlier (h1 : T.H1) (mono : MonoRule T) (neg : NegRule T)
    (h3 : T.H3) (d : T.Fixed g T.bottom) :
    ¬ T.proves T.con ↔ T.Consistent :=
  (restricted h1 (fun a b h => mono a b h.1) neg (h3 g) d).2

inductive V where | x | y | z
open V
def vote (p : V → Prop) := (p x ∧ p y) ∨ (p x ∧ p z) ∨ (p y ∧ p z)
theorem overlap {p : V → Prop} (h : vote p) (n : vote (fun i => ¬ p i)) : False := by
  rcases h with h | h | h <;> rcases n with n | n | n <;> grind

abbrev F := Nat → Prop
def head (p : F) : V → Prop
  | x => p 0
  | y => p 1
  | z => p 2

def box (p : F) (n : Nat) : Prop :=
  if n < 3 then True else if n = 3 then vote (head p) else ∀ i, i < n → p i

def sys : System F where
  bottom _ := False
  imp p q i := p i → q i
  box := box
  proves p := ∀ i, p i
  mp f a i := f i (a i)
  k _ _ _ a _ := a
  s _ _ _ _ f h a := f a (h a)
  absurd _ _ h := h.elim

theorem reflected : sys.Reflects := by
  intro a h i
  have b : box a (i+4) := h (i+4)
  simp only [box,ite_eq_right (show ¬ i+4 < 3 by omega),ite_eq_right (show i+4 ≠ 3 by omega)] at b
  exact b i (by omega)

theorem first : sys.H1 := by
  intro a h i
  change box a i
  unfold box
  split
  · trivial
  split
  · exact Or.inl ⟨h 0,h 1⟩
  · exact fun j _ => h j

theorem lift_rule : MonoRule sys := by
  intro a b h i
  change box a i → box b i
  unfold box
  split
  · exact id
  split
  · rintro (p|p|p)
    · exact Or.inl ⟨h 0 p.1,h 1 p.2⟩
    · exact Or.inr (Or.inl ⟨h 0 p.1,h 2 p.2⟩)
    · exact Or.inr (Or.inr ⟨h 1 p.1,h 2 p.2⟩)
  · exact fun u j hj => h j (u j hj)

theorem neg_rule : NegRule sys := by
  intro a i
  change box (fun j => ¬ a j) i → box a i → box (fun _ => False) i
  unfold box
  split
  · exact fun _ => id
  split
  · intro n p
    exact (overlap (p:=head a) p n).elim
  · exact fun n p j hj => n j hj (p j hj)

theorem introspect : sys.H3 := by
  intro a i
  change box a i → box (box a) i
  unfold box
  split
  · exact id
  split
  · exact fun _ => Or.inl ⟨True.intro,True.intro⟩
  · intro h j hj
    change box a j
    unfold box
    split
    · trivial
    split
    · exact Or.inl ⟨h 0 (by omega),h 1 (by omega)⟩
    · exact fun k hk => h k (by omega)

def g0 : F := fun i => ¬ i < 3

theorem fixed : sys.Fixed g0 sys.bottom := by
  constructor
  · intro i hi
    change ¬ i < 3 at hi
    change ¬ box g0 i
    unfold box
    split
    · contradiction
    split
    · rintro (v|v|v) <;> exact v.1 (by decide)
    · exact fun h => h 0 (by omega) (by decide)
  · intro i h
    change ¬ box g0 i at h
    exact fun hi => h (by simp [box,hi])

theorem failure : ¬ sys.H2 := by
  intro h
  have v : vote (head (fun i => i = 0)) :=
    h (fun i => i ≠ 2) (fun i => i = 0) 3
      (Or.inr (Or.inl ⟨fun _ => rfl,fun e => (e rfl).elim⟩))
      (Or.inl ⟨(fun h => by cases h),(fun h => by cases h)⟩)
  rcases v with v|v|v <;> cases v.2

theorem survives : sys.Consistent ∧ ¬ sys.proves sys.con ∧ ¬ sys.H2 :=
  ⟨fun h => h 0,(earlier first lift_rule neg_rule introspect fixed).mpr
    (fun h => h 0),failure⟩

theorem loss :
    let t := Tests.theory Tests.swapped
    t.Consistent ∧ t.Reflects ∧ t.proves t.con ∧ NegRule t ∧ Replace t ∧
    ∃ g, t.Fixed g t.bottom ∧ ¬ t.Entails (t.box g) (t.box (t.box g)) := by
  let t := Tests.theory Tests.swapped
  obtain ⟨h1,h2,_,diag,refl,con⟩ := Tests.omit_h3
  obtain ⟨g,d⟩ := diag t.bottom
  have r : Replace t := fun _ _ e => System.map_box h1 h2 e.1
  have n : NegRule t := fun a => h2 a t.bottom
  exact ⟨Tests.consistent _,refl,con,n,r,g,d,
    fun h => (restricted h1 r n h d).2.mpr (Tests.consistent _) con⟩
end Boundary

/-!
## Related arguments

Does a truth predicate for the lower theory give a proof of consistency there?
-/

namespace Exchange

open Reconstruction Reconstruction.Stages

-- Only sentences of the lower language have quotation tags.
inductive High
| lower (a : Sentence)
| truth (a : Sentence)
| arr (a b : High)
open High

def read (tr : Sentence → Sentence) : High → Sentence
| lower a => a
| truth a => tr a
| arr a b => arrow (read tr a) (read tr b)

def initial (k : Nat) : Sentence :=
  ⟨fun n => k ≤ n, True, k, fun _ h => ⟨fun _ => trivial,fun _ => h⟩⟩

def past (k : Nat) (a : Sentence) := earlier (arrow (initial k) a)

def tail (k : Nat) : System Sentence where
  bottom := constant False
  imp := arrow
  box := past k
  proves := fun a => ∀ n, k ≤ n → a.run n
  mp := fun ab a n hn => ab n hn (a n hn)
  k := fun _ _ _ _ x _ => x
  s := fun _ _ _ _ _ h g a => h a (g a)
  absurd := fun _ _ _ h => h.elim

abbrev finite (k : Nat) (tr : Sentence → Sentence) (a : High) :=
  (tail k).proves (read tr a)
abbrev ultimate (a : High) := (read id a).limit

def SoundAt (P : High → Prop) (a : Sentence) :=
  P (arr (lower (earlier a)) (truth a))
def TrueAt (P : High → Prop) (a : Sentence) :=
  P (arr (truth a) (lower a)) ∧ P (arr (lower a) (truth a))

theorem baseline : logic.Consistent ∧ logic.Reflects ∧ ¬logic.proves logic.con :=
  ⟨consistent,external_reflection semantics,
    (second derivability.1 derivability.2.1 derivability.2.2 consistency_fixed).mpr consistent⟩

theorem scheme (k : Nat) (a : Sentence) : TrueAt (finite k id) a :=
  ⟨fun _ _ h => h,fun _ _ h => h⟩

theorem conservative (a : Sentence) :
    (finite 0 id (lower a) ↔ logic.proves a) ∧
    (logic.proves (earlier a) → finite 0 id (truth a)) :=
  ⟨⟨fun h n => h n (Nat.zero_le n),fun h n _ => h n⟩,
    fun h n _ => baseline.2.1 a h n⟩

theorem bridge (k : Nat) (tr : Sentence → Sentence) (a : Sentence)
    (sound : SoundAt (finite k tr) a)
    (outward : finite k tr (arr (truth a) (lower a))) :
    finite k tr (lower (localReflection a)) :=
  fun n hn h => outward n hn (sound n hn h)

theorem no_sound : ¬SoundAt (finite 0 id) logic.bottom :=
  fun h => baseline.2.2 ((conservative _).1.mp
    (bridge 0 id _ h (scheme _ _).1))

theorem vacuous : (∀ a, SoundAt (finite 0 (fun _ => constant True)) a) ∧
    ¬TrueAt (finite 0 (fun _ => constant True)) logic.bottom :=
  ⟨fun _ _ _ _ => trivial,fun h => h.1 0 (Nat.zero_le _) trivial⟩

theorem inherited (k : Nat) :
    (SoundAt (finite k id) logic.bottom ↔ 0 < k) ∧
    (finite k id (lower logic.con) ↔ 0 < k) := by
  have eq : finite k id (lower logic.con) ↔ 0 < k :=
    ⟨fun h => (consistency_stages k).mp (h k (Nat.le_refl _)),
      fun h n hn => (consistency_stages n).mpr (Nat.lt_of_lt_of_le h hn)⟩
  exact ⟨eq,eq⟩

theorem reflection_test (k : Nat) (a : Sentence) :
    SoundAt (finite k id) a ↔ ((earlier a).run k → logic.proves a) := by
  constructor
  · intro h early n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases lt : n < k
      · exact early n lt
      · exact h n (by omega) ih
  · intro h n hn p
    exact h (fun i hi => p i (by omega)) n

def failsAt (k : Nat) : Sentence :=
  ⟨fun n => n ≠ k,True,k+1,fun n h => ⟨fun _ => trivial,fun _ => by omega⟩⟩

theorem finite_failure (k : Nat) :
    ¬SoundAt (finite k id) (failsAt k) :=
  fun h => (reflection_test k _).mp h (fun _ hi => Nat.ne_of_lt hi) k rfl

theorem each (a : Sentence) : ∃ k, SoundAt (finite k id) a := by
  refine ⟨a.cutoff+1,(reflection_test _ _).mpr ?_⟩
  intro h n
  by_cases lt : n < a.cutoff+1
  · exact h n lt
  · exact (a.stable n (by omega)).mpr
      ((a.stable a.cutoff (by omega)).mp (h a.cutoff (by omega)))

theorem limit_sound : (∀ a, TrueAt ultimate a ∧ SoundAt ultimate a) ∧
    ultimate (lower logic.con) ∧ ¬ultimate (lower logic.bottom) :=
  ⟨fun _ => ⟨⟨fun h => h,fun h => h⟩,semantics.sound _⟩,
    compatible.2.2.2.2.2.2.1,fun h => h⟩

theorem own_rules (k : Nat) :
    (tail k).H1 ∧ (tail k).H2 ∧ (tail k).H3 ∧ (tail k).Consistent :=
  ⟨fun _ h _ _ i _ hi => h i hi,
    fun _ _ _ _ h p i hi u => h i hi u (p i hi u),
    fun _ _ _ h _ hj _ i hi => h i (Nat.lt_trans hi hj),
    fun h => h k (Nat.le_refl k)⟩

theorem own_fixed (k : Nat) : (tail k).Fixed (tail k).con (tail k).bottom := by
  constructor
  · intro n _ c b
    apply c
    intro i hi hh
    change k ≤ i at hh
    exact b k (by omega) (Nat.le_refl k) (fun j hj h => (Nat.not_le.mpr hj h).elim)
  · intro n _ h f
    apply h
    intro i hi hh
    exact (f i hi hh).elim

theorem compare (k : Nat) :
    finite (k+1) id (lower logic.con) ∧
    ¬finite (k+1) id (lower (tail (k+1)).con) := by
  obtain ⟨a,b,c,d⟩ := own_rules (k+1)
  exact ⟨(inherited _).2.mpr (Nat.zero_lt_succ k),
    (second a b c (own_fixed _)).mpr d⟩

theorem union (a : High) : ultimate a ↔ ∃ k, finite k id a := by
  let x := read id a
  constructor
  · intro h
    exact ⟨x.cutoff,fun n hn => (x.stable n hn).mpr h⟩
  · rintro ⟨k,h⟩
    exact (x.stable (k+x.cutoff) (by omega)).mp (h _ (by omega))

theorem induction_step (a : Sentence)
    (step : ∀ n, (∀ m, m < n → a.run m) → a.run n) : logic.proves a :=
  fun n => Nat.strongRecOn n step

end Exchange

end Philosophy.Arguments.Incompleteness
end
