module

public import Std

/-!
# Spinoza — Substance monism

What does the proof of a single substance need from divine infinity beyond an infinite number
of attributes?
-/

@[expose] public section
namespace Philosophy.Arguments.SubstanceMonism

/-!
Spinoza, Ethics I.14. A candidate need not be granted as a substance
at any index. Indices test what can be conceived consistently. The
argument singles out one and the same g throughout.
-/
namespace Reconstruction

structure Account (W S A : Type) where
  sub : W → S → Prop
  has : S → A → Prop
  conceived : S → Prop

variable {W S A : Type} {m : Account W S A} {g : S}

def Shares (m : Account W S A) (x y : S) : Prop :=
  ∃ a, m.has x a ∧ m.has y a

def SameProfile (m : Account W S A) (x y : S) : Prop :=
  ∀ a, m.has x a ↔ m.has y a

def Expressed (m : Account W S A) := ∀ w x, m.sub w x → ∃ a, m.has x a
def Absolute (m : Account W S A) (g : S) := ∀ a, m.has g a
def Necessary (m : Account W S A) (g : S) := ∀ w, m.sub w g
def Realizable (m : Account W S A) := ∀ x, m.conceived x → ∃ w, m.sub w x

def P5 (m : Account W S A) :=
  ∀ w x y, m.sub w x → m.sub w y → Shares m x y → x = y

def OnlyAt (m : Account W S A) (g : S) (w : W) :=
  m.sub w g ∧ ∀ x, m.sub w x → x = g

def P14 (m : Account W S A) (g : S) (actual : W) :=
  OnlyAt m g actual ∧ ∀ x, m.conceived x → x = g

/-- The negative step of the first proof of I.11. Axiom 7 connects a
conceivable absence to essence. Denial at an index must also be thinkable.
The latter step is separated from the appeal to I.7. -/
theorem first_proof (involves absentThought : S → Prop)
    (seventh : involves g) (ax7 : ∀ x, absentThought x → ¬ involves x)
    (bridge : ∀ w, ¬ m.sub w g → absentThought g) : Necessary m g := by
  intro w
  exact Classical.byContradiction fun h => ax7 g (bridge w h) seventh

/-- Given I.5 and a bearer g, intersecting g's profile is exactly enough.
No assumption of an infinity of attributes is needed at this step. -/
theorem overlap_iff (p5 : P5 m) (express : Expressed m) (w : W) (here : m.sub w g) :
    OnlyAt m g w ↔ ∀ x, m.sub w x → Shares m x g := by
  constructor
  · intro only x hx
    obtain ⟨a, ha⟩ := express w x hx
    have eq := only.2 x hx
    subst x
    exact ⟨a, ha, ha⟩
  · exact fun h => ⟨here, fun x hx => p5 w x g hx here (h x hx)⟩

theorem only_granted (p5 : P5 m) (express : Expressed m) (full : Absolute m g)
    (w : W) (here : m.sub w g) : OnlyAt m g w := by
  apply (overlap_iff p5 express w here).mpr
  intro x hx
  obtain ⟨a, ha⟩ := express w x hx
  exact ⟨a, ha, full a⟩

theorem proposition14 (p5 : P5 m) (express : Expressed m) (full : Absolute m g)
    (p11 : Necessary m g) (bridge : Realizable m) (actual : W) : P14 m g actual := by
  refine ⟨only_granted p5 express full actual (p11 actual), ?_⟩
  intro x thought
  obtain ⟨u, hx⟩ := bridge x thought
  exact (only_granted p5 express full u (p11 u)).2 x hx

/-- What does the argument from distinguishability in I.4 need?
Whole-profile indiscernibility alone leaves partial overlap open. -/
def ProfileIdentity (m : Account W S A) :=
  ∀ w x y, m.sub w x → m.sub w y → SameProfile m x y → x = y

def Determines (m : Account W S A) :=
  ∀ w x y, m.sub w x → m.sub w y → Shares m x y → SameProfile m x y

theorem strength_of_five (express : Expressed m) :
    P5 m ↔ ProfileIdentity m ∧ Determines m := by
  constructor
  · intro p5
    constructor
    · intro w x y hx hy same
      obtain ⟨a, ha⟩ := express w x hx
      exact p5 w x y hx hy ⟨a, ha, (same a).mp ha⟩
    · intro w x y hx hy share
      obtain rfl := p5 w x y hx hy share
      exact fun _ => Iff.rfl
  · exact fun h w x y hx hy share => h.1 w x y hx hy (h.2 w x y hx hy share)

/-- Restrict the proposed converse to Axiom 5 to co-instantiated
substances sharing an attribute. This is weaker in scope than Hladik's I3. -/
def Independence (m : Account W S A) (through : S → S → Prop) :=
  ∀ w x, m.sub w x → through x x ∧ ∀ y, through x y → x = y

def SharedConception (m : Account W S A) (through : S → S → Prop) :=
  ∀ w x y, m.sub w x → m.sub w y → Shares m x y → through x y ∨ through y x

theorem restricted_i3_iff {through : S → S → Prop} (d3 : Independence m through) :
    SharedConception m through ↔ P5 m := by
  constructor
  · intro step w x y hx hy common
    exact (step w x y hx hy common).elim
      ((d3 w x hx).2 y) (fun h => ((d3 w y hy).2 x h).symm)
  · intro p5 w x y hx hy common
    obtain rfl := p5 w x y hx hy common
    exact Or.inl (d3 w x hx).1

/-- Quantifier comparison only. Tag can pick out multiple God candidates.
The distributed statement permits a different y for each substance. -/
def Distributed (m : Account W S A) (tag : S → Prop) :=
  ∀ w x, m.sub w x → ∃ y, m.sub w y ∧ tag y ∧ Shares m x y

theorem distributed_iff (p5 : P5 m) (express : Expressed m) (tag : S → Prop) :
    Distributed m tag ↔ ∀ w x, m.sub w x → tag x := by
  constructor
  · intro h w x hx
    obtain ⟨y, hy, t, share⟩ := h w x hx
    exact (p5 w x y hx hy share).symm ▸ t
  · intro all w x hx
    obtain ⟨a, ha⟩ := express w x hx
    exact ⟨x, hx, all w x hx, a, ha, ha⟩

theorem fixed_iff (p5 : P5 m) (express : Expressed m) (tag : S → Prop) :
    (∃ y, tag y ∧ ∀ w, m.sub w y ∧ ∀ x, m.sub w x → Shares m x y) ↔
    ∃ y, tag y ∧ ∀ w, OnlyAt m y w := by
  constructor
  · rintro ⟨y, t, h⟩
    exact ⟨y, t, fun w => (overlap_iff p5 express w (h w).1).mpr (h w).2⟩
  · rintro ⟨y, t, h⟩
    exact ⟨y, t, fun w => ⟨(h w).1, (overlap_iff p5 express w (h w).1).mp (h w)⟩⟩

/-- A countable injection into the attributes borne by x. -/
def Many (m : Account W S A) (x : S) :=
  ∃ f : Nat → A, (∀ n, m.has x (f n)) ∧ ∀ n k, f n = f k → n = k

def blocks : Account Unit Bool (Bool × Nat) where
  sub := fun _ _ => True
  has := fun x a => x = a.1
  conceived := fun _ => True

theorem infinite_blocks :
    (∀ x, Many blocks x) ∧ (∀ x, ¬ Absolute blocks x) ∧
    Expressed blocks ∧ Realizable blocks ∧ P5 blocks ∧
    Independence blocks Eq ∧ SharedConception blocks Eq ∧
    (∀ x, Necessary blocks x) ∧ Distributed blocks (fun _ => True) ∧
    ¬ ∃ g, OnlyAt blocks g () := by
  have p5 : P5 blocks := by
    rintro _ _ _ _ _ ⟨a, x, y⟩
    exact x.trans y.symm
  have exp : Expressed blocks := fun _ x _ => ⟨(x, 0), rfl⟩
  have ind : Independence blocks Eq := fun _ _ _ => ⟨rfl, fun _ h => h⟩
  refine ⟨fun x => ⟨fun n => (x, n), fun _ => rfl,
    fun _ _ e => congrArg Prod.snd e⟩, ?_, exp, fun _ _ => ⟨(), True.intro⟩,
    p5, ind, (restricted_i3_iff ind).mpr p5, fun _ _ => True.intro,
    (distributed_iff p5 exp _).mpr (fun _ _ _ => True.intro), ?_⟩
  · intro x full
    have h : x = !x := full (!x, 0)
    cases x <;> cases h
  · rintro ⟨g, only⟩
    exact Bool.false_ne_true ((only.2 false True.intro).trans (only.2 true True.intro).symm)

/-- One substance has both infinite families of attributes. A second
has just one of those families. Only the former meets D6 as construed. -/
def overlap : Account Unit Bool (Bool × Nat) where
  sub := fun _ _ => True
  has := fun x a => x = false ∨ a.1 = true
  conceived := fun _ => True

theorem partial_overlap :
    Necessary overlap false ∧ Absolute overlap false ∧
    (∀ x, Many overlap x) ∧ Expressed overlap ∧ Realizable overlap ∧
    ProfileIdentity overlap ∧ ¬ Determines overlap ∧ ¬ P5 overlap ∧
    Independence overlap Eq ∧
    (∀ x y, x = y → Shares overlap x y) ∧
    ¬ SharedConception overlap Eq ∧ ¬ P14 overlap false () := by
  have exp : Expressed overlap := fun _ _ _ => ⟨(true, 0), Or.inr rfl⟩
  have common : Shares overlap false true := ⟨(true, 0), Or.inr rfl, Or.inr rfl⟩
  have diff : ¬ SameProfile overlap false true := by
    intro same
    have h := (same (false, 0)).mp (Or.inl rfl)
    exact h.elim (Ne.symm Bool.false_ne_true) Bool.false_ne_true
  have pid : ProfileIdentity overlap := by
    intro _ x y _ _ same
    cases x <;> cases y
    · rfl
    · exact False.elim (diff same)
    · exact False.elim (diff (fun a => (same a).symm))
    · rfl
  have not5 : ¬ P5 overlap :=
    fun f => Bool.false_ne_true (f () false true True.intro True.intro common)
  have ind : Independence overlap Eq := fun _ _ _ => ⟨rfl, fun _ h => h⟩
  refine ⟨fun _ => True.intro, fun _ => Or.inl rfl,
    fun _ => ⟨fun n => (true, n), fun _ => Or.inr rfl, fun _ _ e => congrArg Prod.snd e⟩,
    exp, fun _ _ => ⟨(), True.intro⟩, pid,
    fun h => not5 ((strength_of_five exp).mpr ⟨pid, h⟩), not5, ind, ?_,
    fun h => not5 ((restricted_i3_iff ind).mp h),
    fun h => Bool.false_ne_true (h.1.2 true True.intro).symm⟩
  exact fun _ _ _ => ⟨(true, 0), Or.inr rfl, Or.inr rfl⟩

/-- A common universe of candidates and attributes for three models.
The second candidate may figure in a thought without being granted. -/
def scenarios (admit : Bool → Bool → Prop) (think : Bool → Prop) :
    Account Bool Bool Nat where
  sub := admit
  has := fun _ _ => True
  conceived := think

def single : Account Bool Bool Nat :=
  scenarios (fun _ x => x = false) (fun x => x = false)

theorem compatible :
    Necessary single false ∧ Absolute single false ∧ Many single false ∧
    Expressed single ∧ P5 single ∧ Realizable single ∧ single.conceived false ∧
    (∀ w, P14 single false w) := by
  have real : Realizable single := fun _ h => ⟨false, h⟩
  have express : Expressed single := fun _ _ _ => ⟨0, True.intro⟩
  have p5 : P5 single := fun _ _ _ h k _ => h.trans k.symm
  have full : Absolute single false := fun _ => True.intro
  have nec : Necessary single false := fun _ => rfl
  exact ⟨nec, full, ⟨id, fun _ => True.intro, fun _ _ e => e⟩, express, p5, real, rfl,
    proposition14 p5 express full nec real⟩

def imagined : Account Bool Bool Nat :=
  scenarios (fun _ x => x = false) (fun _ => True)

theorem conceived_only :
    Necessary imagined false ∧ Absolute imagined false ∧ Expressed imagined ∧
    P5 imagined ∧ (∀ w, OnlyAt imagined false w) ∧
    ¬ Realizable imagined ∧ ¬ P14 imagined false false := by
  refine ⟨fun _ => rfl, fun _ => True.intro, fun _ _ _ => ⟨0, True.intro⟩,
    fun _ _ _ h k _ => h.trans k.symm, fun _ => ⟨rfl, fun _ h => h⟩, ?_,
    fun h => Bool.false_ne_true (h.2 true True.intro).symm⟩
  intro h
  obtain ⟨_, eq⟩ := h true True.intro
  exact Bool.false_ne_true eq.symm

def alternation : Account Bool Bool Nat :=
  scenarios (fun w x => x = w) (fun _ => True)

theorem merely_actual :
    OnlyAt alternation false false ∧ Absolute alternation false ∧
    P5 alternation ∧ Expressed alternation ∧ Realizable alternation ∧
    ¬ Necessary alternation false ∧ ¬ P14 alternation false false :=
  ⟨⟨rfl, fun _ h => h⟩, fun _ => True.intro,
   fun _ _ _ h k _ => h.trans k.symm, fun _ _ _ => ⟨0, True.intro⟩,
   fun x _ => ⟨x, rfl⟩, fun h => Bool.false_ne_true (h true),
   fun h => Bool.false_ne_true (h.2 true True.intro).symm⟩

/-- I.5 alone does not constrain a purported bearer of no attribute. -/
def blank : Account Unit Bool Nat where
  sub := fun _ _ => True
  has := fun x _ => x = false
  conceived := fun _ => True

theorem unexpressed :
    Necessary blank false ∧ Absolute blank false ∧ P5 blank ∧
    Realizable blank ∧ ¬ Expressed blank ∧ ¬ OnlyAt blank false () := by
  refine ⟨fun _ => True.intro, fun _ => rfl, ?_, fun _ _ => ⟨(), True.intro⟩,
    ?_, fun h => Bool.false_ne_true (h.2 true True.intro).symm⟩
  · rintro _ _ _ _ _ ⟨_, hx, hy⟩
    exact hx.trans hy.symm
  · intro h
    obtain ⟨_, bad⟩ := h () true True.intro
    exact Bool.false_ne_true bad.symm

/-- Test all selections from the five displayed commitments, across
arbitrary types of candidates, attributes, and admissible scenarios. -/
structure Selection where
  noSharing : Bool
  expressed : Bool
  allAttributes : Bool
  necessary : Bool
  realizable : Bool

def Forces (t : Selection) : Prop :=
  ∀ (W S A : Type) (m : Account W S A) (g : S) (w : W),
  (t.noSharing = true → P5 m) → (t.expressed = true → Expressed m) →
  (t.allAttributes = true → Absolute m g) → (t.necessary = true → Necessary m g) →
  (t.realizable = true → Realizable m) → P14 m g w

theorem exact_dependencies (t : Selection) :
    Forces t ↔
    t.noSharing = true ∧ t.expressed = true ∧ t.allAttributes = true ∧
    t.necessary = true ∧ t.realizable = true := by
  constructor
  · intro f
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Classical.byContradiction <;> intro missing
    · obtain ⟨n, a, _, e, r, _, _, _, _, _, _, no⟩ := partial_overlap
      exact no (f _ _ _ overlap false () (fun k => False.elim (missing k))
        (fun _ => e) (fun _ => a) (fun _ => n) (fun _ => r))
    · obtain ⟨n, a, p, r, _, no⟩ := unexpressed
      exact no (f _ _ _ blank false () (fun _ => p)
        (fun k => False.elim (missing k)) (fun _ => a) (fun _ => n) (fun _ => r)).1
    · obtain ⟨_, _, e, r, p, _, _, n, _, no⟩ := infinite_blocks
      exact no ⟨false, (f _ _ _ blocks false () (fun _ => p)
        (fun _ => e) (fun k => False.elim (missing k)) (fun _ => n false) (fun _ => r)).1⟩
    · obtain ⟨_, a, p, e, r, _, no⟩ := merely_actual
      exact no (f _ _ _ alternation false false (fun _ => p)
        (fun _ => e) (fun _ => a) (fun k => False.elim (missing k)) (fun _ => r))
    · obtain ⟨n, a, e, p, _, _, no⟩ := conceived_only
      exact no (f _ _ _ imagined false false (fun _ => p)
        (fun _ => e) (fun _ => a) (fun _ => n) (fun k => False.elim (missing k)))
  · rintro ⟨p, e, a, n, r⟩ _ _ _ _ _ w hp he ha hn hr
    exact proposition14 (hp p) (he e) (ha a) (hn n) (hr r) w

end Reconstruction

end Philosophy.Arguments.SubstanceMonism
end
