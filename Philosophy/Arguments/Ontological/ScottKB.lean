module

public import Std

@[expose] public section
namespace Philosophy.Arguments.Ontological

/-!
# Scott's ontological argument in quantified modal KB

Independent Lean reconstruction of the results of Benzmüller and Woltzenlogel
Paleo.
All substantive premises are arguments. Worlds need not have self-loops.
-/

namespace ScottKB

abbrev Access (W : Type) := W → W → Prop
abbrev Sentence (W : Type) := W → Prop
abbrev Property (W I : Type) := I → Sentence W
abbrev Positive (W I : Type) := Property W I → Sentence W

variable {W I : Type} {R : Access W} {P : Positive W I}

def valid (f : Sentence W) : Prop := ∀ w, f w
def box (r : Access W) (f : Sentence W) : Sentence W :=
  fun w => ∀ v, r w v → f v
def dia (r : Access W) (f : Sentence W) : Sentence W :=
  fun w => ∃ v, r w v ∧ f v
def ex (p : Property W I) : Sentence W := fun w => ∃ x, p x w
def neg (p : Property W I) : Property W I := fun x w => ¬ p x w
def entails (r : Access W) (p q : Property W I) : Sentence W :=
  box r (fun v => ∀ x, p x v → q x v)
def B (r : Access W) : Prop := ∀ w v, r w v → r v w

-- D1, D2 and D3. In D2 Scott requires actual possession.
def G (pos : Positive W I) : Property W I :=
  fun x w => ∀ p, pos p w → p x w
def ess (r : Access W) (p : Property W I) : Property W I :=
  fun x w => p x w ∧ ∀ q, q x w → entails r p q w
def NE (r : Access W) : Property W I :=
  fun x w => ∀ p, ess r p x w → box r (ex p) w

-- These propositions are global. In particular A2 is evaluated at the
-- world where the positivity premise holds, with necessity relative to it.
def A1a (pos : Positive W I) : Prop := ∀ p w, pos (neg p) w → ¬ pos p w
def A1b (pos : Positive W I) : Prop := ∀ p w, ¬ pos p w → pos (neg p) w
def A2 (r : Access W) (pos : Positive W I) : Prop :=
  ∀ p q w, pos p w → entails r p q w → pos q w
def A3 (pos : Positive W I) : Prop := valid (pos (G pos))
def A4 (r : Access W) (pos : Positive W I) : Prop :=
  ∀ p w, pos p w → box r (pos p) w
def A5 (r : Access W) (pos : Positive W I) : Prop := valid (pos (NE r))

structure Scott (r : Access W) (pos : Positive W I) : Prop where
  a1a : A1a pos
  a1b : A1b pos
  a2 : A2 r pos
  a3 : A3 pos
  a4 : A4 r pos
  a5 : A5 r pos

/-! ## Reconstructing the AFP proof, with dependencies visible -/

-- K suffices for T1, C and T2. These statements have no frame premise.
theorem positive_possible (a1a : A1a P) (a2 : A2 R P) (p : Property W I) (w : W)
    (hp : P p w) : dia R (ex p) w := by
  apply Classical.byContradiction
  intro impossible
  have entail : entails R p (neg p) w := by
    intro v edge y h
    exact fun _ => impossible ⟨v, edge, y, h⟩
  exact a1a p w (a2 p (neg p) w hp entail) hp

theorem godlike_possible (a1a : A1a P) (a2 : A2 R P) (a3 : A3 P) :
    valid (dia R (ex (G P))) :=
  fun w => positive_possible a1a a2 (G P) w (a3 w)

theorem godlike_essence (a1b : A1b P) (a4 : A4 R P) {x : I} {w : W} (gx : G P x w) :
    ess R (G P) x w := by
  refine ⟨gx, ?_⟩
  intro q qx v edge y gy
  have pq : P q w := Classical.byContradiction fun h => gx (neg q) (a1b q w h) qx
  exact gy q (a4 q w pq v edge)

-- T2 and A5 give a local conditional. It needs no symmetry.
theorem necessary_at_witness (t2 : ∀ y v, G P y v → ess R (G P) y v) (a5 : A5 R P)
    {w : W} {x : I} (gx : G P x w) : box R (ex (G P)) w :=
  gx (NE R) (a5 w) (G P) (t2 x w gx)

-- Take a possible witness at v. The reverse edge brings existence back
-- to w. Apply the local conditional at w to cover *all* its successors.
theorem from_c_and_t2 (c : valid (dia R (ex (G P))))
    (t2 : ∀ y v, G P y v → ess R (G P) y v) (a5 : A5 R P) (sym : B R) :
    valid (box R (ex (G P))) := by
  intro w
  obtain ⟨v, edge, x, gx⟩ := c w
  obtain ⟨y, gy⟩ := necessary_at_witness t2 a5 gx w (sym w v edge)
  exact necessary_at_witness t2 a5 gy

theorem necessary_existence (sc : Scott R P) (sym : B R) : valid (box R (ex (G P))) :=
  from_c_and_t2 (godlike_possible sc.a1a sc.a2 sc.a3) (fun _ _ g => godlike_essence sc.a1b sc.a4 g) sc.a5 sym

-- C2 has its own proof. Simply stripping the box of T3 would require T.
theorem godlike_exists (sc : Scott R P) (sym : B R) : valid (ex (G P)) := by
  intro w
  obtain ⟨v, edge, _⟩ := positive_possible sc.a1a sc.a2 (G P) w (sc.a3 w)
  exact necessary_existence sc sym v w (sym w v edge)

def leibniz (x y : I) : Sentence W :=
  fun w => ∀ p : Property W I, p x w → p y w

theorem flawlessness (a1b : A1b P) {w : W} {x : I} (gx : G P x w)
    (p : Property W I) (h : ¬ P p w) : ¬ p x w :=
  gx (neg p) (a1b p w h)

theorem from_flawlessness
    (fg : ∀ p x w, G P x w → ¬ P p w → ¬ p x w)
    {w : W} {x y : I} (gx : G P x w)
    (gy : G P y w) : leibniz x y w := by
  intro p px
  exact gy p (Classical.byContradiction fun h => fg p x w gx h px)

theorem monotheism (a1b : A1b P) {w : W} {x y : I} (gx : G P x w)
    (gy : G P y w) : leibniz x y w :=
  from_flawlessness (fun p _ _ g => flawlessness a1b g p) gx gy

theorem unique_at (a1b : A1b P) {w : W} {x y : I} (gx : G P x w)
    (gy : G P y w) : x = y :=
  monotheism a1b gx gy (fun z _ => x = z) rfl

def Collapse (r : Access W) : Prop := ∀ (f : Sentence W) w, f w → box r f w

-- In the original AFP entry this claim is left open. The proof here
-- lifts a sentence to a property by ignoring its individual argument.
theorem from_t2_and_t3 (t2 : ∀ y v, G P y v → ess R (G P) y v)
    (t3 : valid (box R (ex (G P)))) (sym : B R) : Collapse R := by
  intro f w fw v edge
  obtain ⟨x, gx⟩ := t3 v w (sym w v edge)
  obtain ⟨y, gy⟩ := t3 w v edge
  exact (t2 x w gx).2 (fun _ u => f u) fw v edge y gy

theorem modal_collapse (sc : Scott R P) (sym : B R) : Collapse R :=
  from_t2_and_t3 (fun _ _ g => godlike_essence sc.a1b sc.a4 g) (necessary_existence sc sym) sym

/-! ## The empty property and the missing conjunct in Gödel's D2 -/

namespace Original

def ess0 (r : Access W) (p : Property W I) : Property W I :=
  fun x w => ∀ q, q x w → entails r p q w
def NE0 (r : Access W) : Property W I :=
  fun x w => ∀ p, ess0 r p x w → box r (ex p) w
def empty : Property W I := fun _ _ => False

theorem empty_essence (x : I) (w : W) : ess0 R empty x w := by
  intro _ _ _ _ _ h
  exact False.elim h

theorem scott_rejects_empty (x : I) (w : W) : ¬ ess R empty x w := fun h => h.1

-- In K one cannot assume that a possible world has any successor. A
-- second application of T1 there supplies it, because A5 holds globally.
theorem refutation_k (a1a : A1a P) (a2 : A2 R P) (a5 : valid (P (NE0 R)))
    (w : W) : False := by
  obtain ⟨v, _, x, ne⟩ := positive_possible a1a a2 (NE0 R) w (a5 w)
  obtain ⟨u, edge, _⟩ := positive_possible a1a a2 (NE0 R) v (a5 v)
  obtain ⟨_, h⟩ := ne empty (empty_essence x v) u edge
  exact h

end Original

/-! ## Additional results for the full predicate domains used here

Unlike the preceding derivation of necessary_existence, this argument explicitly quantifies
over properties that name a world. Conclusions about frame identity depend
on that expressive assumption.
-/

def point (x : I) (w : W) : Property W I := fun y v => x = y ∧ w = v

theorem point_essence (r : Access W) (x : I) (w : W) : ess r (point x w) x w := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro q qx v _ y atPoint
  obtain ⟨rfl, rfl⟩ := atPoint
  exact qx

theorem ne_iff (r : Access W) (x : I) (w : W) :
    NE r x w ↔ ∀ v, r w v → w = v := by
  constructor
  · intro ne v edge
    obtain ⟨_, h⟩ := ne (point x w) (point_essence r x w) v edge
    exact h.2
  · intro same p hp v edge
    cases same v edge
    exact ⟨x, hp.1⟩

def Diagonal (r : Access W) : Prop := ∀ w v, r w v ↔ w = v

-- T1 at NE supplies a successor v. By symmetry w is a successor of v.
-- Thus v = w. Now NE at w forces every edge out of w to be its self-loop.
theorem diagonal (a1a : A1a P) (a2 : A2 R P) (a5 : A5 R P) (sym : B R) :
    Diagonal R := by
  intro w v
  obtain ⟨u, edge, x, ne⟩ := positive_possible a1a a2 (NE R) w (a5 w)
  have same := (ne_iff R x u).mp ne
  have hw : u = w := same w (sym w u edge)
  subst u
  exact ⟨same v, fun h => h ▸ edge⟩

theorem reduced_t3 (a1a : A1a P) (a2 : A2 R P) (a3 : A3 P) (a5 : A5 R P)
    (sym : B R) : valid (box R (ex (G P))) := by
  intro _ v _
  obtain ⟨u, edge, witness⟩ := godlike_possible a1a a2 a3 v
  cases (diagonal a1a a2 a5 sym v u).mp edge
  exact witness

theorem reduced_mc (a1a : A1a P) (a2 : A2 R P) (a5 : A5 R P)
    (sym : B R) : Collapse R := by
  intro f w fw v edge
  cases (diagonal a1a a2 a5 sym w v).mp edge
  exact fw

def Represented (pos : Positive W I) : Prop :=
  ∀ w, ∃ x, ∀ p, pos p w ↔ p x w

theorem represented (sc : Scott R P) (sym : B R) : Represented P := by
  intro w
  obtain ⟨x, gx⟩ := godlike_exists sc sym w
  refine ⟨x, fun p => ⟨gx p, ?_⟩⟩
  intro px
  exact Classical.byContradiction fun h => flawlessness sc.a1b gx p h px

theorem from_representation (d : Diagonal R) (rep : Represented P) :
    Scott R P ∧ B R := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p w hn hp
    obtain ⟨x, e⟩ := rep w
    exact (e (neg p)).mp hn ((e p).mp hp)
  · intro p w hn
    obtain ⟨x, e⟩ := rep w
    exact (e (neg p)).mpr fun px => hn ((e p).mpr px)
  · intro p q w hp he
    obtain ⟨x, e⟩ := rep w
    exact (e q).mpr (he w ((d w w).mpr rfl) x ((e p).mp hp))
  · intro w
    obtain ⟨x, e⟩ := rep w
    exact (e (G P)).mpr fun p => (e p).mp
  · intro _ w hp v edge
    cases (d w v).mp edge
    exact hp
  · intro w
    obtain ⟨x, e⟩ := rep w
    exact (e (NE R)).mpr ((ne_iff R x w).mpr fun v => (d w v).mp)
  · intro w v edge
    exact (d v w).mpr ((d w v).mp edge).symm

theorem characterize :
    (Scott R P ∧ B R) ↔ (Diagonal R ∧ Represented P) := by
  constructor
  · rintro ⟨sc, sym⟩
    exact ⟨diagonal sc.a1a sc.a2 sc.a5 sym, represented sc sym⟩
  · rintro ⟨d, rep⟩
    exact from_representation d rep

def pointed (a : W → I) : Positive W I := fun p w => p (a w) w

theorem pointed_model (a : W → I) : Scott Eq (pointed a) ∧ B (@Eq W) :=
  from_representation (fun _ _ => Iff.rfl) (fun w => ⟨a w, fun _ => Iff.rfl⟩)

-- A concrete consistency witness. Both types are inhabited.
theorem singleton_model : Scott Eq (pointed (fun _ : Unit => ())) ∧ B (@Eq Unit) :=
  pointed_model (fun _ : Unit => ())

-- The nonemptiness assumption supplies a selected individual for the converse.
theorem frame_iff (i : I) (r : Access W) :
    (∃ pos : Positive W I, Scott r pos ∧ B r) ↔ Diagonal r := by
  constructor
  · rintro ⟨_, h⟩
    exact (characterize.mp h).1
  · intro d
    exact ⟨pointed (fun _ => i), from_representation d (fun _ => ⟨i, fun _ => Iff.rfl⟩)⟩

theorem universal_implies_single_world (sc : Scott R P) (univ : ∀ w v, R w v) :
    ∀ w v : W, w = v :=
  fun w v => (diagonal sc.a1a sc.a2 sc.a5 (fun _ _ _ => univ _ _) w v).mp (univ w v)

-- A model with two separate worlds. Uniqueness within worlds does not
-- supply one and the same God-like individual across all components.
theorem two_world_model :
    Scott Eq (pointed (fun b : Bool => b)) ∧ B (@Eq Bool) ∧
    ¬ (∃ x, ∀ w, G (pointed (fun b : Bool => b)) x w) := by
  obtain ⟨sc, sym⟩ := pointed_model (fun b : Bool => b)
  refine ⟨sc, sym, ?_⟩
  rintro ⟨x, gx⟩
  have hf : x = false := gx false (fun y _ => y = false) rfl
  have ht : x = true := gx true (fun y _ => y = true) rfl
  exact Bool.noConfusion (hf.symm.trans ht)

/-! ## Sensitivity tests

Each of the five premises of reduced_t3 has a countermodel satisfying the
other four, even with A1b and A4 restored. All valuations below are concrete
functions over the *entire* property type, with no finite property list.
-/

namespace Tests

def Target (r : Access W) (pos : Positive W I) : Prop :=
  valid (box r (ex (G pos)))
def EssenceClaim (r : Access W) (pos : Positive W I) : Prop :=
  ∀ x w, G pos x w → ess r (G pos) x w

def allR : Access Bool := fun _ _ => True
def allPos : Positive Bool Unit := fun _ _ => True

-- Dropping A1a allows even the empty property to be positive.
theorem omit_a1a :
    ¬ A1a allPos ∧ A1b allPos ∧ A2 allR allPos ∧ A3 allPos ∧ A4 allR allPos ∧
    A5 allR allPos ∧ B allR ∧ ¬ Target allR allPos := by
  refine ⟨fun a => a Original.empty true True.intro True.intro,
    fun _ _ _ => True.intro, fun _ _ _ _ _ => True.intro, fun _ => True.intro,
    fun _ _ _ _ _ => True.intro, fun _ => True.intro, fun _ _ _ => True.intro, ?_⟩
  intro target
  obtain ⟨_, g⟩ := target true true True.intro
  exact g Original.empty True.intro

-- Reverse point-evaluation makes the empty property positive and
-- the universal property negative. NE is false at the chosen world.
def reversePos : Positive Bool Unit := fun p _ => ¬ p () true

theorem omit_a2 :
    A1a reversePos ∧ A1b reversePos ∧ ¬ A2 allR reversePos ∧ A3 reversePos ∧
    A4 allR reversePos ∧ A5 allR reversePos ∧ B allR ∧ ¬ Target allR reversePos := by
  have ng : ∀ x w, ¬ G reversePos x w :=
    fun _ _ g => g Original.empty (fun h => h)
  refine ⟨fun _ _ h => h, fun _ _ h => h, ?_, fun _ => ng () true,
    fun _ _ hp _ _ => hp, ?_, fun _ _ _ => True.intro, ?_⟩
  · intro a2
    have h := a2 Original.empty (fun _ _ => True) true (fun h => h)
      (fun _ _ _ _ => True.intro)
    exact h True.intro
  · intro _ ne
    exact Bool.noConfusion ((ne_iff allR () true).mp ne false True.intro)
  · intro target
    obtain ⟨x, gx⟩ := target true true True.intro
    exact ng x true gx

inductive Three where
  | a | b | c
  deriving Nonempty

-- Majority on three individuals is self-dual and monotone, but no
-- individual has every majority property. This isolates the work of A3.
def majority : Positive Unit Three :=
  fun p w => (p .a w ∧ p .b w) ∨ (p .a w ∧ p .c w) ∨ (p .b w ∧ p .c w)

theorem majority_no_g : ∀ x, ¬ G majority x () := by
  intro x gx
  have pos : majority (fun y _ => y ≠ x) () := by
    cases x <;> simp [majority]
  exact gx (fun y _ => y ≠ x) pos rfl

theorem omit_a3 :
    A1a majority ∧ A1b majority ∧ A2 Eq majority ∧ ¬ A3 majority ∧
    A4 Eq majority ∧ A5 Eq majority ∧ B (@Eq Unit) ∧ ¬ Target Eq majority := by
  have ng := majority_no_g
  refine ⟨?_, ?_, ?_, ?_, fun _ _ hp _ edge => edge ▸ hp,
    ?_, fun _ _ h => h.symm, ?_⟩
  · intro p w
    unfold majority neg
    grind
  · intro p w
    unfold majority neg
    grind
  · intro p q w hp entail
    have h := entail w rfl
    unfold majority at hp ⊢
    grind
  · intro a3
    have h := a3 ()
    rcases h with h | h | h
    · exact ng .a h.1
    · exact ng .a h.1
    · exact ng .b h.1
  · intro w
    exact Or.inl ⟨(ne_iff Eq Three.a w).mpr (fun _ h => h), (ne_iff Eq Three.b w).mpr (fun _ h => h)⟩
  · intro target
    obtain ⟨x, gx⟩ := target () () rfl
    exact ng x gx

-- Both remaining tests use the same positivity predicate. Every world
-- judges a property by the sole individual's exemplification at true.
def anchor : Positive Bool Unit := fun p _ => p () true

theorem anchor_rules (r : Access Bool) (arrive : ∀ w, r w true) :
    A1a anchor ∧ A1b anchor ∧ A2 r anchor ∧ A3 anchor ∧ A4 r anchor := by
  exact ⟨fun _ _ h => h, fun _ _ h => h,
    fun _ _ w hp he => he true (arrive w) () hp,
    fun _ _ hp => hp, fun _ _ hp _ _ => hp⟩

theorem no_witness_at_false : ¬ ex (G anchor) false := by
  rintro ⟨_, g⟩
  exact Bool.noConfusion (g (fun _ w => w = true) rfl)

theorem miss (r : Access Bool) (loop : r false false) : ¬ Target r anchor :=
  fun target => no_witness_at_false (target false false loop)

theorem omit_a5 :
    A1a anchor ∧ A1b anchor ∧ A2 allR anchor ∧ A3 anchor ∧ A4 allR anchor ∧
    ¬ A5 allR anchor ∧ B allR ∧ ¬ Target allR anchor ∧ ¬ Collapse allR := by
  obtain ⟨a, b, c, d, e⟩ := anchor_rules allR (fun _ => True.intro)
  refine ⟨a, b, c, d, e, ?_, fun _ _ _ => True.intro, miss allR True.intro, ?_⟩
  · intro a5
    exact Bool.noConfusion ((ne_iff allR () true).mp (a5 true) false True.intro)
  · intro mc
    exact Bool.noConfusion (mc (fun w => w = false) false rfl true True.intro)

-- The false world reaches both worlds. The true world sees only itself.
-- This is reflexive and transitive. Removing symmetry really matters.
def directed : Access Bool := fun w v => w = false ∨ v = true

theorem omit_b :
    Scott directed anchor ∧ ¬ B directed ∧
    (∀ w, directed w w) ∧
    (∀ w v u, directed w v → directed v u → directed w u) ∧
    ¬ Target directed anchor ∧ ¬ valid (ex (G anchor)) ∧ ¬ Collapse directed := by
  obtain ⟨a, b, c, d, e⟩ := anchor_rules directed (fun _ => Or.inr rfl)
  refine ⟨⟨a, b, c, d, e, ?_⟩, ?_, ?_, ?_, miss directed (Or.inl rfl),
    fun h => no_witness_at_false (h false), ?_⟩
  · intro _
    apply (ne_iff directed () true).mpr
    intro v edge
    exact edge.elim (fun bad => Bool.noConfusion bad) Eq.symm
  · intro sym
    have h := sym false true (Or.inl rfl)
    simp [directed] at h
  · intro w
    cases w
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro w v u h k
    unfold directed at *
    grind
  · intro mc
    exact Bool.noConfusion (mc (fun w => w = false) false rfl true (Or.inl rfl))

-- One world, two individuals. Positive means possessed by both. Both
-- are God-like, yet their individual properties can distinguish them.
def common : Positive Unit Bool := fun p w => ∀ x, p x w
theorem common_g (x : Bool) : G common x () := fun _ hp => hp x

theorem omit_a1b :
    A1a common ∧ ¬ A1b common ∧ A2 Eq common ∧ A3 common ∧ A4 Eq common ∧
    A5 Eq common ∧ B (@Eq Unit) ∧ ¬ EssenceClaim Eq common := by
  refine ⟨fun _ _ hn hp => hn true (hp true), ?_,
    fun _ _ w hp he x => he w rfl x (hp x), fun _ x => common_g x,
    fun _ _ hp _ e => e ▸ hp, fun w x => (ne_iff Eq x w).mpr fun _ h => h,
    fun _ _ h => h.symm, ?_⟩
  · intro a1b
    have h : ¬ common (fun x _ => x = true) () :=
      fun h => Bool.noConfusion (h false)
    exact a1b (fun x _ => x = true) () h true rfl
  · intro t2
    have e := t2 true () (common_g true)
    exact Bool.noConfusion (e.2 (fun x _ => x = true) rfl () rfl false (common_g false))

-- Before A5 enters the argument, A4 is indispensable to T2.
def here : Positive Bool Unit := pointed (fun _ => ())
theorem here_g (w : Bool) : G here () w := fun _ hp => hp

theorem omit_a4_a5 :
    A1a here ∧ A1b here ∧ A2 allR here ∧ A3 here ∧ ¬ A4 allR here ∧
    ¬ A5 allR here ∧ B allR ∧ ¬ EssenceClaim allR here := by
  refine ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ w hp he => he w True.intro () hp,
    here_g, ?_, ?_, fun _ _ _ => True.intro, ?_⟩
  · intro a4
    exact Bool.noConfusion (a4 (fun _ w => w = false) false rfl true True.intro)
  · intro a5
    exact Bool.noConfusion ((ne_iff allR () true).mp (a5 true) false True.intro)
  · intro t2
    have e := t2 () false (here_g false)
    exact Bool.noConfusion (e.2 (fun _ w => w = false) rfl true True.intro () (here_g true))

-- A5 is available only later in the published sequence. In this embedding
-- it can do A4's work for T2 by constraining successors at the witness.
theorem t2_with_a5 (a1b : A1b P) (a5 : A5 R P) : EssenceClaim R P := by
  intro x w gx
  refine ⟨gx, ?_⟩
  intro q qx v edge y gy
  have ne := gx (NE R) (a5 w)
  cases (ne_iff R x w).mp ne v edge
  exact monotheism a1b gx gy q qx

end Tests

/-! ## Exact premise dependencies

A selection asks which of the seven assumptions must hold. The claims
below quantify over all selections and all nonempty domains in Type,
including infinite ones. Positive and negative results are proved by
implication and countermodel, without running a finite search.
-/

namespace Dependency

open Tests

structure Selection where
  k1a : Prop
  k1b : Prop
  k2 : Prop
  k3 : Prop
  k4 : Prop
  k5 : Prop
  kB : Prop

structure Retained (s : Selection) (r : Access W) (pos : Positive W I) : Prop where
  a1a : s.k1a → A1a pos
  a1b : s.k1b → A1b pos
  a2 : s.k2 → A2 r pos
  a3 : s.k3 → A3 pos
  a4 : s.k4 → A4 r pos
  a5 : s.k5 → A5 r pos
  sym : s.kB → B r

abbrev Claim := (W I : Type) → Access W → Positive W I → Prop
def Forces (s : Selection) (claim : Claim) : Prop :=
  ∀ {W I : Type} [Nonempty W] [Nonempty I] {r : Access W} {pos : Positive W I},
    Retained s r pos → claim W I r pos

def claimT1 : Claim := fun _ _ r pos => ∀ p w, pos p w → dia r (ex p) w
def claimC : Claim := fun _ _ r pos => valid (dia r (ex (G pos)))
def claimT2 : Claim := fun _ _ r pos => EssenceClaim r pos
def claimT3 : Claim := fun _ _ r pos => Target r pos
def claimC2 : Claim := fun _ _ _ pos => valid (ex (G pos))
def claimFlawlessness : Claim := fun _ _ _ pos =>
  ∀ p x w, G pos x w → ¬ pos p w → ¬ p x w
def claimMonotheism : Claim := fun _ _ _ pos =>
  ∀ x y w, G pos x w → G pos y w → leibniz x y w
def claimMC : Claim := fun _ _ r _ => Collapse r

variable {s : Selection}

theorem missing1a (h : ¬ s.k1a) : Retained s allR allPos := by
  obtain ⟨_, b, c, d, e, f, g, _⟩ := omit_a1a
  exact ⟨fun k => (h k).elim, fun _ => b, fun _ => c, fun _ => d,
    fun _ => e, fun _ => f, fun _ => g⟩

theorem missing1b (h : ¬ s.k1b) : Retained s Eq common := by
  obtain ⟨a, _, c, d, e, f, g, _⟩ := omit_a1b
  exact ⟨fun _ => a, fun k => (h k).elim, fun _ => c, fun _ => d,
    fun _ => e, fun _ => f, fun _ => g⟩

theorem missing2 (h : ¬ s.k2) : Retained s allR reversePos := by
  obtain ⟨a, b, _, d, e, f, g, _⟩ := omit_a2
  exact ⟨fun _ => a, fun _ => b, fun k => (h k).elim, fun _ => d,
    fun _ => e, fun _ => f, fun _ => g⟩

theorem missing3 (h : ¬ s.k3) : Retained s Eq majority := by
  obtain ⟨a, b, c, _, e, f, g, _⟩ := omit_a3
  exact ⟨fun _ => a, fun _ => b, fun _ => c, fun k => (h k).elim,
    fun _ => e, fun _ => f, fun _ => g⟩

theorem missing45 (h : ¬ (s.k4 ∨ s.k5)) : Retained s allR here := by
  obtain ⟨a, b, c, d, _, _, g, _⟩ := omit_a4_a5
  exact ⟨fun _ => a, fun _ => b, fun _ => c, fun _ => d,
    fun k => (h (.inl k)).elim, fun k => (h (.inr k)).elim, fun _ => g⟩

theorem missing5 (h : ¬ s.k5) : Retained s allR anchor := by
  obtain ⟨a, b, c, d, e, _, g, _⟩ := omit_a5
  exact ⟨fun _ => a, fun _ => b, fun _ => c, fun _ => d,
    fun _ => e, fun k => (h k).elim, fun _ => g⟩

theorem missing_b (h : ¬ s.kB) : Retained s directed anchor := by
  obtain ⟨sc, _⟩ := omit_b
  exact ⟨fun _ => sc.a1a, fun _ => sc.a1b, fun _ => sc.a2, fun _ => sc.a3,
    fun _ => sc.a4, fun _ => sc.a5, fun k => (h k).elim⟩

theorem t1_iff (s : Selection) :
    Forces s claimT1 ↔ s.k1a ∧ s.k2 := by
  constructor
  · intro guarantee
    constructor
    · apply Classical.byContradiction
      intro h
      obtain ⟨_, _, _, empty⟩ := guarantee (missing1a h) Original.empty true True.intro
      exact empty
    · apply Classical.byContradiction
      intro h
      obtain ⟨_, _, _, empty⟩ := guarantee (missing2 h) Original.empty true (fun u => u)
      exact empty
  · rintro ⟨k, l⟩ _ _ _ _ _ _ m
    exact positive_possible (m.a1a k) (m.a2 l)

theorem c_iff (s : Selection) :
    Forces s claimC ↔ s.k1a ∧ s.k2 ∧ s.k3 := by
  constructor
  · intro guarantee
    refine ⟨?_, ?_, ?_⟩
    · apply Classical.byContradiction
      intro h
      obtain ⟨_, _, _, g⟩ := guarantee (missing1a h) true
      exact g Original.empty True.intro
    · apply Classical.byContradiction
      intro h
      obtain ⟨_, _, _, g⟩ := guarantee (missing2 h) true
      exact g Original.empty (fun u => u)
    · apply Classical.byContradiction
      intro h
      obtain ⟨_, _, x, g⟩ := guarantee (missing3 h) ()
      exact majority_no_g x g
  · rintro ⟨k, l, n⟩ _ _ _ _ _ _ m
    exact godlike_possible (m.a1a k) (m.a2 l) (m.a3 n)

theorem t2_iff (s : Selection) :
    Forces s claimT2 ↔ s.k1b ∧ (s.k4 ∨ s.k5) := by
  constructor
  · intro guarantee
    obtain ⟨_, _, _, _, _, _, _, fails1⟩ := omit_a1b
    obtain ⟨_, _, _, _, _, _, _, fails45⟩ := omit_a4_a5
    exact ⟨Classical.byContradiction fun h => fails1 (guarantee (missing1b h)),
      Classical.byContradiction fun h => fails45 (guarantee (missing45 h))⟩
  · rintro ⟨k, l⟩ _ _ _ _ _ _ m
    rcases l with l | l
    · exact fun _ _ gx => godlike_essence (m.a1b k) (m.a4 l) gx
    · exact t2_with_a5 (m.a1b k) (m.a5 l)

def core (s : Selection) : Prop := s.k1a ∧ s.k2 ∧ s.k3 ∧ s.k5 ∧ s.kB

theorem t3_iff (s : Selection) : Forces s claimT3 ↔ core s := by
  constructor
  · intro guarantee
    obtain ⟨_, _, _, _, _, _, _, f1⟩ := omit_a1a
    obtain ⟨_, _, _, _, _, _, _, f2⟩ := omit_a2
    obtain ⟨_, _, _, _, _, _, _, f3⟩ := omit_a3
    obtain ⟨_, _, _, _, _, _, _, f5, _⟩ := omit_a5
    obtain ⟨_, _, _, _, fb, _, _⟩ := omit_b
    exact ⟨Classical.byContradiction fun h => f1 (guarantee (missing1a h)),
      Classical.byContradiction fun h => f2 (guarantee (missing2 h)),
      Classical.byContradiction fun h => f3 (guarantee (missing3 h)),
      Classical.byContradiction fun h => f5 (guarantee (missing5 h)),
      Classical.byContradiction fun h => fb (guarantee (missing_b h))⟩
  · rintro ⟨k, l, n, z, b⟩ _ _ _ _ _ _ m
    exact reduced_t3 (m.a1a k) (m.a2 l) (m.a3 n) (m.a5 z) (m.sym b)

theorem c2_iff (s : Selection) : Forces s claimC2 ↔ core s := by
  constructor
  · intro guarantee
    apply (t3_iff s).mp
    intro _ _ _ _ _ _ m _ v _
    exact guarantee m v
  · rintro ⟨k, l, n, z, b⟩ _ _ _ _ _ _ m w
    have d := diagonal (m.a1a k) (m.a2 l) (m.a5 z) (m.sym b)
    exact reduced_t3 (m.a1a k) (m.a2 l) (m.a3 n) (m.a5 z) (m.sym b)
      w w ((d w w).mpr rfl)

theorem flawlessness_iff (s : Selection) : Forces s claimFlawlessness ↔ s.k1b := by
  constructor
  · intro guarantee
    apply Classical.byContradiction
    intro h
    exact guarantee (missing1b h) (fun x _ => x = true) true () (common_g true)
      (fun hp => Bool.noConfusion (hp false)) rfl
  · intro k _ _ _ _ _ _ m p _ _ gx
    exact flawlessness (m.a1b k) gx p

theorem monotheism_iff (s : Selection) : Forces s claimMonotheism ↔ s.k1b := by
  constructor
  · intro guarantee
    apply Classical.byContradiction
    intro h
    have eq := guarantee (missing1b h) true false () (common_g true) (common_g false)
    exact Bool.noConfusion (eq (fun x _ => x = true) rfl)
  · intro k _ _ _ _ _ _ m _ _ _ gx gy
    exact monotheism (m.a1b k) gx gy

theorem mc_iff (s : Selection) :
    Forces s claimMC ↔ s.k1a ∧ s.k2 ∧ s.k5 ∧ s.kB := by
  constructor
  · intro guarantee
    obtain ⟨_, _, _, _, _, _, _, _, failAll⟩ := omit_a5
    obtain ⟨_, _, _, _, _, _, failDirected⟩ := omit_b
    exact ⟨Classical.byContradiction fun h => failAll (guarantee (missing1a h)),
      Classical.byContradiction fun h => failAll (guarantee (missing2 h)),
      Classical.byContradiction fun h => failAll (guarantee (missing5 h)),
      Classical.byContradiction fun h => failDirected (guarantee (missing_b h))⟩
  · rintro ⟨k, l, n, b⟩ _ _ _ _ _ _ m
    exact reduced_mc (m.a1a k) (m.a2 l) (m.a5 n) (m.sym b)

end Dependency

/-! ## Varying individual domains, with unrestricted properties

Guard each individual quantifier by E x w. The individual carrier remains
fixed, but the inhabitants at a world may vary arbitrarily. See the authors'
Quantified_KB_varying.ax and T3_KB_vary_max.p.
-/

namespace Varying

variable {E : Property W I}

def exAt (e p : Property W I) : Sentence W := fun w => ∃ x, e x w ∧ p x w
def entailsAt (e : Property W I) (r : Access W) (p q : Property W I) : Sentence W :=
  box r (fun v => ∀ x, e x v → p x v → q x v)
def essAt (e : Property W I) (r : Access W) (p : Property W I) : Property W I :=
  fun x w => p x w ∧ ∀ q, q x w → entailsAt e r p q w
def neAt (e : Property W I) (r : Access W) : Property W I :=
  fun x w => ∀ p, essAt e r p x w → box r (exAt e p) w
def a2At (e : Property W I) (r : Access W) (pos : Positive W I) : Prop :=
  ∀ p q w, pos p w → entailsAt e r p q w → pos q w
def a5At (e : Property W I) (r : Access W) (pos : Positive W I) : Prop :=
  valid (pos (neAt e r))

structure Theory (e : Property W I) (r : Access W) (pos : Positive W I) : Prop where
  inhabitants : ∀ w, ∃ x, e x w
  a1a : A1a pos
  a1b : A1b pos
  a2 : a2At e r pos
  a3 : A3 pos
  a4 : A4 r pos
  a5 : a5At e r pos

theorem t1_at (a1a : A1a P) (a2 : a2At E R P) (p : Property W I)
    (w : W) (hp : P p w) : dia R (exAt E p) w := by
  apply Classical.byContradiction
  intro h
  have he : entailsAt E R p (neg p) w := by
    intro v edge x existsX px
    exact fun _ => h ⟨v, edge, x, existsX, px⟩
  exact a1a p w (a2 p (neg p) w hp he) hp

theorem c_at (a1a : A1a P) (a2 : a2At E R P) (a3 : A3 P) :
    valid (dia R (exAt E (G P))) :=
  fun w => t1_at a1a a2 (G P) w (a3 w)

theorem lift_essence {p : Property W I} {x : I} {w : W}
    (essence : ess R p x w) : essAt E R p x w :=
  ⟨essence.1, fun q qx v edge y _ py => essence.2 q qx v edge y py⟩

def isT2 (e : Property W I) (r : Access W) (pos : Positive W I) : Prop :=
  ∀ x w, e x w → G pos x w → essAt e r (G pos) x w

theorem t2_at (e : Property W I) (a1b : A1b P) (a4 : A4 R P) : isT2 e R P :=
  fun _ _ _ gx => lift_essence (godlike_essence a1b a4 gx)

theorem from_c_and_t2_at (c : valid (dia R (exAt E (G P))))
    (t2 : isT2 E R P) (a5 : a5At E R P) (sym : B R) :
    valid (box R (exAt E (G P))) := by
  intro w
  obtain ⟨v, edge, x, exv, gx⟩ := c w
  have atV := gx (neAt E R) (a5 v) (G P) (t2 x v exv gx)
  obtain ⟨y, eyw, gy⟩ := atV w (sym w v edge)
  exact gy (neAt E R) (a5 w) (G P) (t2 y w eyw gy)

theorem t3_at (sc : Theory E R P) (sym : B R) : valid (box R (exAt E (G P))) :=
  from_c_and_t2_at (c_at sc.a1a sc.a2 sc.a3) (t2_at E sc.a1b sc.a4) sc.a5 sym

theorem c2_at (sc : Theory E R P) (sym : B R) : valid (exAt E (G P)) := by
  intro w
  obtain ⟨v, edge, _⟩ := c_at sc.a1a sc.a2 sc.a3 w
  exact t3_at sc sym v w (sym w v edge)

theorem from_t2_and_t3_at (t2 : isT2 E R P) (t3 : valid (box R (exAt E (G P))))
    (sym : B R) : Collapse R := by
  intro f w fw v edge
  obtain ⟨x, exw, gx⟩ := t3 v w (sym w v edge)
  obtain ⟨y, eyv, gy⟩ := t3 w v edge
  exact (t2 x w exw gx).2 (fun _ u => f u) fw v edge y eyv gy

theorem mc_at (sc : Theory E R P) (sym : B R) : Collapse R :=
  from_t2_and_t3_at (t2_at E sc.a1b sc.a4) (t3_at sc sym) sym

theorem flawlessness_at (e : Property W I) (a1b : A1b P) :
    ∀ p x w, e x w → G P x w → ¬ P p w → ¬ p x w :=
  fun p _ _ _ gx => flawlessness a1b gx p

theorem monotheism_at (e : Property W I) (a1b : A1b P) :
    ∀ x y w, e x w → e y w → G P x w → G P y w → x = y :=
  fun _ _ _ _ _ gx gy => unique_at a1b gx gy

-- Wernhard §3.4, Macro 23. The second conjunct is important in this case.
theorem ne_at_iff (e : Property W I) (r : Access W) (x : I) (w : W) :
    neAt e r x w ↔ ∀ v, r w v → w = v ∧ e x v := by
  constructor
  · intro ne v edge
    obtain ⟨y, ey, h, same⟩ := ne (point x w) (lift_essence (point_essence r x w)) v edge
    cases h
    exact ⟨same, ey⟩
  · intro same p hp v edge
    obtain ⟨eq, exv⟩ := same v edge
    cases eq
    exact ⟨x, exv, hp.1⟩

def representedAt (e : Property W I) (pos : Positive W I) : Prop :=
  ∀ w, ∃ x, e x w ∧ ∀ p, pos p w ↔ p x w

theorem a2_forget (a2 : a2At E R P) : A2 R P :=
  fun p q w hp he => a2 p q w hp (fun v edge y _ => he v edge y)

theorem a5_forget (a2 : a2At E R P) (a5 : a5At E R P) : A5 R P := by
  intro w
  apply a2 (neAt E R) (NE R) w (a5 w)
  intro v _ y _ h
  exact (ne_iff R y v).mpr fun u hu => ((ne_at_iff E R y v).mp h u hu).1

theorem forget (sc : Theory E R P) : Scott R P :=
  ⟨sc.a1a, sc.a1b, a2_forget sc.a2, sc.a3, sc.a4, a5_forget sc.a2 sc.a5⟩

theorem characterize_at :
    (Theory E R P ∧ B R) ↔ (Diagonal R ∧ representedAt E P) := by
  constructor
  · rintro ⟨sc, sym⟩
    refine ⟨(characterize.mp ⟨forget sc, sym⟩).1, ?_⟩
    intro w
    obtain ⟨x, exw, gx⟩ := c2_at sc sym w
    refine ⟨x, exw, fun p => ⟨gx p, ?_⟩⟩
    intro px
    exact Classical.byContradiction fun h => flawlessness sc.a1b gx p h px
  · rintro ⟨d, rep⟩
    have repConst : Represented P := by
      intro w
      obtain ⟨x, _, h⟩ := rep w
      exact ⟨x, h⟩
    obtain ⟨sc, sym⟩ := from_representation d repConst
    refine ⟨⟨?_, sc.a1a, sc.a1b, ?_, sc.a3, sc.a4, ?_⟩, sym⟩
    · intro w
      obtain ⟨x, h, _⟩ := rep w
      exact ⟨x, h⟩
    · intro p q w hp he
      obtain ⟨x, exw, eq⟩ := rep w
      exact (eq q).mpr (he w ((d w w).mpr rfl) x exw ((eq p).mp hp))
    · intro w
      obtain ⟨x, exw, eq⟩ := rep w
      apply (eq (neAt E R)).mpr
      apply (ne_at_iff E R x w).mpr
      intro v edge
      cases (d w v).mp edge
      exact ⟨rfl, exw⟩

-- With no local restriction this encoding recovers the constant one.
def everywhere : Property W I := fun _ _ => True

theorem everywhere_ex (p : Property W I) : exAt everywhere p = ex p := by
  funext w
  apply propext
  simp [exAt, ex, everywhere]

theorem everywhere_ess (r : Access W) (p : Property W I) :
    essAt everywhere r p = ess r p := by
  funext x w
  apply propext
  simp [essAt, ess, entailsAt, entails, box, everywhere]

theorem everywhere_ne (r : Access W) :
    neAt (everywhere : Property W I) r = NE r := by
  funext x w
  apply propext
  simp [neAt, NE, everywhere_ess, everywhere_ex]

theorem constant_iff [Nonempty I] :
    Theory everywhere R P ↔ Scott R P := by
  refine ⟨forget, ?_⟩
  intro sc
  refine ⟨?_, sc.a1a, sc.a1b, ?_, sc.a3, sc.a4, ?_⟩
  · intro _
    obtain ⟨x⟩ := ‹Nonempty I›
    exact ⟨x, True.intro⟩
  · intro p q w hp he
    exact sc.a2 p q w hp fun v edge y => he v edge y True.intro
  · unfold a5At
    rw [everywhere_ne]
    exact sc.a5

-- A proper variation. Only false exists at false, both exist at true.
def population : Property Bool Bool := fun x w => x = false ∨ w = true
def localChoice : Positive Bool Bool := pointed (fun w => w)

theorem varying_model :
    Theory population Eq localChoice ∧ B (@Eq Bool) ∧
    (¬ population true false) ∧ population true true := by
  have h : Theory population Eq localChoice ∧ B (@Eq Bool) := by
    apply characterize_at.mpr
    refine ⟨fun _ _ => Iff.rfl, ?_⟩
    intro w
    refine ⟨w, ?_, fun _ => Iff.rfl⟩
    cases w <;> simp [population]
  exact ⟨h.1, h.2, by simp [population], Or.inr rfl⟩

-- Without symmetry, populations can differ across an actual edge.
def atTrue : Positive Bool Bool := fun p _ => p true true

theorem varying_countermodel_k :
    Theory population Tests.directed atTrue ∧
    Tests.directed false true ∧ ¬ population true false ∧ population true true ∧
    ¬ valid (box Tests.directed (exAt population (G atTrue))) ∧
    ¬ Collapse Tests.directed := by
  have h : Theory population Tests.directed atTrue := by
    refine ⟨fun _ => ⟨false, Or.inl rfl⟩, fun _ _ h => h, fun _ _ h => h,
      fun _ _ _ hp he => he true (Or.inr rfl) true (Or.inr rfl) hp,
      fun _ _ hp => hp, fun _ _ hp _ _ => hp, ?_⟩
    intro _
    apply (ne_at_iff population Tests.directed true true).mpr
    intro v edge
    have eq : true = v := edge.elim (fun bad => Bool.noConfusion bad) Eq.symm
    exact ⟨eq, Or.inr eq.symm⟩
  refine ⟨h, Or.inr rfl, by simp [population], Or.inr rfl, ?_, ?_⟩
  · intro t3
    obtain ⟨_, _, g⟩ := t3 false false (Or.inl rfl)
    exact Bool.noConfusion (g (fun _ w => w = true) rfl)
  · exact Tests.omit_b.2.2.2.2.2.2

-- Removing Scott's guard from D2 again suffices for a contradiction.
def ess0At (e : Property W I) (r : Access W) (p : Property W I) : Property W I :=
  fun x w => ∀ q, q x w → entailsAt e r p q w
def ne0At (e : Property W I) (r : Access W) : Property W I :=
  fun x w => ∀ p, ess0At e r p x w → box r (exAt e p) w

theorem refutation_k_at (a1a : A1a P) (a2 : a2At E R P)
    (a5 : valid (P (ne0At E R))) (w : W) : False := by
  obtain ⟨v, _, x, _, ne⟩ := t1_at a1a a2 (ne0At E R) w (a5 w)
  obtain ⟨u, edge, _⟩ := t1_at a1a a2 (ne0At E R) v (a5 v)
  have emptyEss : ess0At E R Original.empty x v :=
    fun _ _ _ _ _ _ h => False.elim h
  obtain ⟨_, _, empty⟩ := ne Original.empty emptyEss u edge
  exact empty

end Varying

/-! ## Frame conditions beyond the seven switches

Wernhard §4, macros 34–37 distinguish a local step from the step in
which the witness proposition persists everywhere. In this section all
elements of W are worlds and sentences are arbitrary predicates on W.
-/
namespace Frames

def weak (r : Access W) : Prop :=
  ∀ x y z, r x y → r x z → y ≠ x → y ≠ z → r y x ∨ r y z

def localStep (r : Access W) : Prop :=
  ∀ (f : Sentence W) x, (f x → box r f x) →
    dia r (fun y => f y ∧ (f y → box r f y)) x → box r f x

theorem weak_iff (r : Access W) : weak r ↔ localStep r := by
  constructor
  · intro cond f x atX possible z xz
    obtain ⟨y, xy, fy, atY⟩ := possible
    by_cases same : y = x
    · cases same
      exact atX fy z xz
    by_cases equal : y = z
    · cases equal
      exact fy
    rcases cond x y z xy xz same equal with yx | yz
    · exact atX (atY fy x yx) z xz
    · exact atY fy z yz
  · intro step x y z xy xz neX neZ
    by_cases yx : r y x
    · exact .inl yx
    let f := fun v => y = v ∨ r y v
    have noX : ¬ f x := fun h => h.elim neX yx
    have fz : f z := step f x (fun h => (noX h).elim)
      ⟨y, xy, .inl rfl, fun _ _ edge => .inr edge⟩ z xz
    exact .inr (fz.resolve_left neZ)

def euclidean (r : Access W) : Prop := ∀ x y z, r x y → r x z → r y z

theorem weaker (r : Access W) : B r ∨ euclidean r → weak r := by
  rintro (sym | eucl) x y z xy xz _ _
  · exact Or.inl (sym _ _ xy)
  · exact Or.inr (eucl _ _ _ xy xz)

def oneEdge : Access Bool := fun x y => x = false ∧ y = true

theorem strictly_weaker : weak oneEdge ∧ ¬ (B oneEdge ∨ euclidean oneEdge) := by
  refine ⟨fun _ _ _ xy xz _ neq => (neq (xy.2.trans xz.2.symm)).elim, ?_⟩
  have edge : oneEdge false true := ⟨rfl, rfl⟩
  rintro (sym | eucl)
  · exact Bool.noConfusion (sym _ _ edge).1
  · exact Bool.noConfusion (eucl _ _ _ edge edge).1

-- If the conditional is available at every world, it propagates
-- through paths of any finite length. This is a relation on frames,
-- without any definition of God-likeness or positivity in the premise.
inductive Reach (r : Access W) (start : W) : W → Prop where
  | refl : Reach r start start
  | step {u v} : Reach r start u → r u v → Reach r start v

def connectedSuccessors (r : Access W) : Prop :=
  ∀ x y z, r x y → r x z → Reach r y z

def globalStep (r : Access W) : Prop :=
  ∀ f : Sentence W, (∀ u, f u → box r f u) → ∀ x, dia r f x → box r f x

theorem connected_iff (r : Access W) : connectedSuccessors r ↔ globalStep r := by
  constructor
  · intro cond f persist x possible z xz
    obtain ⟨y, xy, fy⟩ := possible
    have reaches := cond x y z xy xz
    clear xz
    induction reaches with
    | refl => exact fy
    | step _ edge ih => exact persist _ ih _ edge
  · intro h x y z xy xz
    exact h (Reach r y) (fun _ reach _ edge => .step reach edge) x ⟨y, xy, .refl⟩ z xz

theorem local_implies_global (h : localStep R) : globalStep R := by
  intro f persist x possible
  obtain ⟨y, edge, fy⟩ := possible
  exact h f x (persist x) ⟨y, edge, fy, persist y⟩

open Tests in
def cycle : Access Three := fun x y =>
  x = .a ∨ (x = .b ∧ y = .c) ∨ (x = .c ∧ y = .a)

open Tests in
theorem local_strict : globalStep cycle ∧ ¬ localStep cycle := by
  constructor
  · apply (connected_iff cycle).mp
    intro _ y z _ _
    have viaA : Reach cycle y .a := by
      cases y with
      | a => exact .refl
      | b => exact .step (.step .refl (.inr (.inl ⟨rfl, rfl⟩))) (.inr (.inr ⟨rfl, rfl⟩))
      | c => exact .step .refl (.inr (.inr ⟨rfl, rfl⟩))
    exact .step viaA (.inl rfl)
  · intro h
    have bad := (weak_iff cycle).mpr h .a .b .a (.inl rfl) (.inl rfl)
      (by intro k; cases k) (by intro k; cases k)
    simp [cycle] at bad

theorem t3_from_paths (sc : Scott R P) (conn : connectedSuccessors R) :
    valid (box R (ex (G P))) := by
  have persist : ∀ u, ex (G P) u → box R (ex (G P)) u := by
    rintro _ ⟨_, g⟩
    exact necessary_at_witness (fun _ _ h => godlike_essence sc.a1b sc.a4 h) sc.a5 g
  exact fun w => (connected_iff R).mp conn _ persist w (godlike_possible sc.a1a sc.a2 sc.a3 w)

def functional (r : Access W) : Prop := ∀ x y z, r x y → r x z → y = z

-- For models already satisfying the Scott postulates, positivity agrees
-- along every edge. Two distinct successor worlds with God-like witnesses
-- could then be separated by a world-specific property. This is impossible.
theorem t3_iff_functional (sc : Scott R P) :
    valid (box R (ex (G P))) ↔ functional R := by
  constructor
  · intro t3 x y z xy xz
    obtain ⟨u, gu⟩ := t3 x y xy
    obtain ⟨v, gv⟩ := t3 x z xz
    let p : Property W I := fun _ w => y = w
    have hp : P p x := by
      apply Classical.byContradiction
      intro negp
      exact gu (neg p) (sc.a4 _ x (sc.a1b p x negp) y xy) rfl
    exact gv p (sc.a4 p x hp z xz)
  · intro one x z xz
    obtain ⟨y, xy, h⟩ := godlike_possible sc.a1a sc.a2 sc.a3 x
    cases one x y z xy xz
    exact h

theorem c2_iff_diagonal (sc : Scott R P) : valid (ex (G P)) ↔ Diagonal R := by
  constructor
  · intro actual w v
    obtain ⟨x, gx⟩ := actual w
    have same := (ne_iff R x w).mp (gx (NE R) (sc.a5 w))
    obtain ⟨u, edge, _⟩ := godlike_possible sc.a1a sc.a2 sc.a3 w
    cases same u edge
    exact ⟨same v, fun eq => eq ▸ edge⟩
  · intro d w
    obtain ⟨v, edge, witness⟩ := godlike_possible sc.a1a sc.a2 sc.a3 w
    cases (d w v).mp edge
    exact witness

-- A K-model satisfying T3 with neither C2 nor MC. This separates the
-- claims even though the same seven-switch selections force T3 and C2.
def toTrue : Access Bool := fun _ y => y = true

open Tests in
theorem separation_k :
    Scott toTrue anchor ∧ ¬ B toTrue ∧ valid (box toTrue (ex (G anchor))) ∧
    ¬ valid (ex (G anchor)) ∧ ¬ Collapse toTrue := by
  obtain ⟨a, b, c, d, e⟩ := anchor_rules toTrue (fun _ => rfl)
  have sc : Scott toTrue anchor :=
    ⟨a, b, c, d, e, fun _ => (ne_iff toTrue () true).mpr fun _ edge => edge.symm⟩
  refine ⟨sc, fun sym => Bool.noConfusion (sym false true rfl),
    (t3_iff_functional sc).mpr (fun _ _ _ h k => Eq.trans h (Eq.symm k)),
    fun h => no_witness_at_false (h false), ?_⟩
  intro mc
  exact Bool.noConfusion (mc (fun w => w = false) false rfl true rfl)
end Frames

/-! ## How much comprehension does the benchmark proof use?

In this section D lists the properties over which quantifiers range.
The main argument goes through using complement closure and admission of
the two distinguished properties. The minimal-premise shortcut via frame
identity is deliberately absent. This is a semantic fragment, with no
claim of a completeness theorem for an object-language calculus.
-/

namespace Admissible

abbrev Domain (W I : Type) := Property W I → Prop
variable {D : Domain W I} {E : Property W I}
open Varying

def god (d : Domain W I) (pos : Positive W I) : Property W I :=
  fun x w => ∀ p, d p → pos p w → p x w

def essence (d : Domain W I) (e : Property W I) (r : Access W) (p : Property W I) :
    Property W I :=
  fun x w => p x w ∧ ∀ q, d q → q x w → entailsAt e r p q w

def nec (d : Domain W I) (e : Property W I) (r : Access W) : Property W I :=
  fun x w => ∀ p, d p → essence d e r p x w → box r (exAt e p) w

structure Postulates (d : Domain W I) (e : Property W I) (r : Access W)
    (pos : Positive W I) : Prop where
  complements : ∀ p, d p → d (neg p)
  godAllowed : d (god d pos)
  necAllowed : d (nec d e r)
  a1a : ∀ p, d p → ∀ w, pos (neg p) w → ¬ pos p w
  a1b : ∀ p, d p → ∀ w, ¬ pos p w → pos (neg p) w
  a2 : ∀ p q, d p → d q → ∀ w, pos p w → entailsAt e r p q w → pos q w
  a3 : valid (pos (god d pos))
  a4 : ∀ p, d p → ∀ w, pos p w → box r (pos p) w
  a5 : valid (pos (nec d e r))

theorem possible (sc : Postulates D E R P) {p : Property W I}
    (ok : D p) {w : W} (hp : P p w) : dia R (exAt E p) w := by
  apply Classical.byContradiction
  intro impossible
  have he : entailsAt E R p (neg p) w := by
    intro v edge x existsX px _
    exact impossible ⟨v, edge, x, existsX, px⟩
  exact sc.a1a p ok w (sc.a2 p (neg p) ok (sc.complements p ok) w hp he) hp

theorem essential (sc : Postulates D E R P) {x : I} {w : W}
    (gx : god D P x w) : essence D E R (god D P) x w := by
  refine ⟨gx, ?_⟩
  intro q ok qx v edge y _ gy
  have positive : P q w := Classical.byContradiction fun h =>
    gx (neg q) (sc.complements q ok) (sc.a1b q ok w h) qx
  exact gy q ok (sc.a4 q ok w positive v edge)

theorem persist (sc : Postulates D E R P) (w : W) :
    exAt E (god D P) w → box R (exAt E (god D P)) w := by
  rintro ⟨_, _, g⟩
  exact g (nec D E R) sc.necAllowed (sc.a5 w) (god D P) sc.godAllowed (essential sc g)

theorem necessary (sc : Postulates D E R P) (sym : B R) :
    valid (box R (exAt E (god D P))) := by
  intro w
  obtain ⟨v, edge, here⟩ := possible sc sc.godAllowed (sc.a3 w)
  exact persist sc w (persist sc v here w (sym w v edge))

theorem collapse_on (sc : Postulates D E R P) (sym : B R)
    (f : Sentence W) (ok : D (fun _ => f)) : ∀ w, f w → box R f w := by
  intro w fw v edge
  obtain ⟨_, _, gx⟩ := necessary sc sym v w (sym w v edge)
  obtain ⟨y, ey, gy⟩ := necessary sc sym w v edge
  exact (essential sc gx).2 (fun _ => f) ok fw v edge y ey gy

-- Recover the preceding guard semantics by accepting every property.
def full : Domain W I := fun _ => True

theorem full_god (pos : Positive W I) : god full pos = G pos := by
  funext x w
  simp [god, full, G]

theorem full_essence (e : Property W I) (r : Access W) (p : Property W I) :
    essence full e r p = essAt e r p := by
  funext x w
  simp [essence, full, essAt]

theorem full_ne (e : Property W I) (r : Access W) :
    nec full e r = neAt e r := by
  funext x w
  simp only [nec, full_essence, neAt]
  simp [full]

theorem full_postulates : Postulates full E R P ↔
    A1a P ∧ A1b P ∧ a2At E R P ∧ A3 P ∧ A4 R P ∧ a5At E R P := by
  constructor
  · intro sc
    refine ⟨fun p => sc.a1a p True.intro, fun p => sc.a1b p True.intro,
      fun p q => sc.a2 p q True.intro True.intro, ?_, fun p => sc.a4 p True.intro, ?_⟩
    · simpa only [full_god, A3] using sc.a3
    · simpa only [full_ne, a5At] using sc.a5
  · rintro ⟨a, b, c, d, e, f⟩
    refine ⟨fun _ _ => True.intro, True.intro, True.intro, fun p _ => a p,
      fun p _ => b p, fun p q _ _ => c p q, ?_, fun p _ => e p, ?_⟩
    · simpa only [full_god, A3] using d
    · simpa only [full_ne, a5At] using f

end Admissible

/-! ## Guarded form of the path test

Take every element of W to be a world. For arbitrary populations,
including empty ones, this captures the universal inference from godlike_possible and
the globally persistent existence claim to necessary_existence at an arbitrary world.
This is a transitive-closure characterization, not a first-order one.
-/
namespace Frames
open Varying

def guardedStep (e : Property W I) (r : Access W) : Prop :=
  ∀ g : Property W I, (∀ u, exAt e g u → box r (exAt e g) u) →
    ∀ x, dia r (exAt e g) x → box r (exAt e g) x

def guardedPaths (e : Property W I) (r : Access W) : Prop :=
  ∀ x y z, r x y → r x z → (∀ u, Reach r y u → ∃ i, e i u) → Reach r y z

theorem along_path (f : Sentence W) (persist : ∀ u, f u → box R f u)
    {y z : W} (fy : f y) (path : Reach R y z) : f z := by
  induction path with
  | refl => exact fy
  | step _ edge ih => exact persist _ ih _ edge

theorem guarded_iff (e : Property W I) (r : Access W) :
    guardedPaths e r ↔ guardedStep e r := by
  constructor
  · intro cond g persist x possible z xz
    obtain ⟨y, xy, gy⟩ := possible
    have everywhereReachable : ∀ u, Reach r y u → ∃ i, e i u := by
      intro u path
      obtain ⟨i, hi, _⟩ := along_path (exAt e g) persist gy path
      exact ⟨i, hi⟩
    exact along_path (exAt e g) persist gy (cond x y z xy xz everywhereReachable)
  · intro h x y z xy xz inhabited
    let g : Property W I := fun _ w => Reach r y w
    have same : ∀ u, exAt e g u ↔ Reach r y u := by
      intro u
      constructor
      · rintro ⟨_, _, path⟩
        exact path
      · intro path
        obtain ⟨i, hi⟩ := inhabited u path
        exact ⟨i, hi, path⟩
    have persist : ∀ u, exAt e g u → box r (exAt e g) u :=
      fun u gu v edge => (same v).mpr (.step ((same u).mp gu) edge)
    exact (same z).mp (h g persist x ⟨y, xy, (same y).mpr .refl⟩ z xz)

theorem inhabited_iff (e : Property W I) (r : Access W) (live : ∀ w, ∃ i, e i w) :
    guardedStep e r ↔ connectedSuccessors r := by
  rw [← guarded_iff]
  exact ⟨fun h x y z xy xz => h x y z xy xz (fun u _ => live u),
    fun h x y z xy xz _ => h x y z xy xz⟩

-- Collapse for every sentence is precisely the subidentity condition.
theorem collapse_iff (r : Access W) :
    Collapse r ↔ ∀ w v, r w v → w = v := by
  constructor
  · intro h w v edge
    exact h (fun z => w = z) w rfl v edge
  · intro h _ w f v edge
    cases h w v edge
    exact f

theorem persistence_from_collapse (h : Collapse R) (pos : Positive W I) : A4 R pos :=
  fun p w hp => h (pos p) w hp

end Frames

/-! ## Recheck all seven switches with varying populations

Necessity of the premise sets follows by specializing to the inhabited
constant case. Sufficiency is proved with the actualist guards intact.
-/
namespace Varying
open Dependency
variable {s : Selection} {E : Property W I}

structure RetainedAt (s : Selection) (e : Property W I)
    (r : Access W) (pos : Positive W I) : Prop where
  inhabitants : ∀ w, ∃ x, e x w
  a1a : s.k1a → A1a pos
  a1b : s.k1b → A1b pos
  a2 : s.k2 → a2At e r pos
  a3 : s.k3 → A3 pos
  a4 : s.k4 → A4 r pos
  a5 : s.k5 → a5At e r pos
  sym : s.kB → B r

abbrev TestAt := (W I : Type) → Property W I → Access W → Positive W I → Prop
def ForcesAt (s : Selection) (test : TestAt) : Prop :=
  ∀ {W I : Type} [Nonempty W] [Nonempty I] {e : Property W I}
    {r : Access W} {pos : Positive W I}, RetainedAt s e r pos → test W I e r pos

theorem specialize [Nonempty I] (h : Retained s R P) : RetainedAt s everywhere R P := by
  refine ⟨?_, h.a1a, h.a1b, ?_, h.a3, h.a4, ?_, h.sym⟩
  · intro _
    obtain ⟨x⟩ := ‹Nonempty I›
    exact ⟨x, True.intro⟩
  · intro k p q w hp he
    exact h.a2 k p q w hp fun v edge y => he v edge y True.intro
  · intro k
    unfold a5At
    rw [everywhere_ne]
    exact h.a5 k

def testT1 : TestAt := fun _ _ e r pos => ∀ p w, pos p w → dia r (exAt e p) w
def testC : TestAt := fun _ _ e r pos => valid (dia r (exAt e (G pos)))
def testT2 : TestAt := fun _ _ e r pos => isT2 e r pos
def testT3 : TestAt := fun _ _ e r pos => valid (box r (exAt e (G pos)))
def testC2 : TestAt := fun _ _ e _ pos => valid (exAt e (G pos))
def testF : TestAt := fun _ _ e _ pos => ∀ p x w, e x w → G pos x w → ¬ pos p w → ¬ p x w
def testM : TestAt := fun _ _ e _ pos => ∀ x y w, e x w → e y w → G pos x w → G pos y w → x = y
def testMC : TestAt := fun _ _ _ r _ => Collapse r

theorem t1_iff_at (s : Selection) : ForcesAt s testT1 ↔ s.k1a ∧ s.k2 := by
  constructor
  · intro h
    apply (t1_iff s).mp
    intro _ _ _ _ _ _ m p w hp
    rw [← everywhere_ex]
    exact h (specialize m) p w hp
  · rintro ⟨k, l⟩ _ _ _ _ _ _ _ m
    exact t1_at (m.a1a k) (m.a2 l)

theorem c_iff_at (s : Selection) : ForcesAt s testC ↔ s.k1a ∧ s.k2 ∧ s.k3 := by
  constructor
  · intro h
    apply (c_iff s).mp
    intro _ _ _ _ _ _ m
    simpa only [testC, claimC, everywhere_ex] using h (specialize m)
  · rintro ⟨k, l, n⟩ _ _ _ _ _ _ _ m
    exact c_at (m.a1a k) (m.a2 l) (m.a3 n)

theorem t2_iff_at (s : Selection) : ForcesAt s testT2 ↔ s.k1b ∧ (s.k4 ∨ s.k5) := by
  constructor
  · intro h
    apply (t2_iff s).mp
    intro _ _ _ _ _ _ m x w gx
    rw [← everywhere_ess]
    exact h (specialize m) x w True.intro gx
  · rintro ⟨k, l⟩ _ _ _ _ e r p m
    rcases l with l | l
    · exact t2_at e (m.a1b k) (m.a4 l)
    · intro x w _ gx
      refine ⟨gx, ?_⟩
      intro q qx v edge y _ gy
      have ne := gx (neAt e r) (m.a5 l w)
      cases ((ne_at_iff e r x w).mp ne v edge).1
      exact monotheism (m.a1b k) gx gy q qx

theorem reduced_at (h : core s) (m : RetainedAt s E R P) : valid (exAt E (G P)) := by
  obtain ⟨k, l, n, z, b⟩ := h
  have d := diagonal (m.a1a k) (a2_forget (m.a2 l))
    (a5_forget (m.a2 l) (m.a5 z)) (m.sym b)
  intro w
  obtain ⟨v, edge, witness⟩ := c_at (m.a1a k) (m.a2 l) (m.a3 n) w
  cases (d w v).mp edge
  exact witness

theorem t3_iff_at (s : Selection) : ForcesAt s testT3 ↔ core s := by
  constructor
  · intro h
    apply (t3_iff s).mp
    intro _ _ _ _ _ _ m
    simpa only [testT3, claimT3, Tests.Target, everywhere_ex] using h (specialize m)
  · intro h _ _ _ _ _ _ _ m _ v _
    exact reduced_at h m v

theorem c2_iff_at (s : Selection) : ForcesAt s testC2 ↔ core s := by
  constructor
  · intro h
    apply (c2_iff s).mp
    intro _ _ _ _ _ _ m
    simpa only [testC2, claimC2, everywhere_ex] using h (specialize m)
  · intro h _ _ _ _ _ _ _ m
    exact reduced_at h m

theorem flawlessness_iff_at (s : Selection) : ForcesAt s testF ↔ s.k1b := by
  constructor
  · intro h
    apply (flawlessness_iff s).mp
    intro _ _ _ _ _ _ m p x w
    exact h (specialize m) p x w True.intro
  · intro k _ _ _ _ e _ _ m
    exact flawlessness_at e (m.a1b k)

theorem monotheism_iff_at (s : Selection) : ForcesAt s testM ↔ s.k1b := by
  constructor
  · intro h
    apply (monotheism_iff s).mp
    intro _ _ _ _ _ _ m x y w gx gy
    cases h (specialize m) x y w True.intro True.intro gx gy
    exact fun _ hx => hx
  · intro k _ _ _ _ e _ _ m
    exact monotheism_at e (m.a1b k)

theorem mc_iff_at (s : Selection) :
    ForcesAt s testMC ↔ s.k1a ∧ s.k2 ∧ s.k5 ∧ s.kB := by
  constructor
  · intro h
    apply (mc_iff s).mp
    intro _ _ _ _ _ _ m
    exact h (specialize m)
  · rintro ⟨k, l, n, b⟩ _ _ _ _ _ _ _ m
    exact reduced_mc (m.a1a k) (a2_forget (m.a2 l))
      (a5_forget (m.a2 l) (m.a5 n)) (m.sym b)

end Varying

/-! ## Additional controls and comparisons -/

-- The AFP cites only T1, T3, the definition of G and symmetry for C2.
-- If no individual at w were God-like, an arbitrary individual there
-- would miss a positive property. T1 would then supply a successor.
-- Isabelle's types are nonempty. We expose that assumption at this step.
theorem c2_from_t1_t3 [Nonempty I] (t1 : ∀ p w, P p w → dia R (ex p) w)
    (t3 : valid (box R (ex (G P)))) (sym : B R) : valid (ex (G P)) := by
  intro w
  apply Classical.byContradiction
  intro noG
  obtain ⟨x⟩ := ‹Nonempty I›
  apply noG
  refine ⟨x, ?_⟩
  intro p hp
  obtain ⟨v, edge, _⟩ := t1 p w hp
  exact False.elim (noG (t3 v w (sym w v edge)))

namespace Frames

theorem weak_on_reflexive (refl : ∀ x, R x x) : weak R ↔ B R := by
  constructor
  · intro h x y xy
    by_cases e : y = x
    · cases e
      exact refl x
    exact (h x y x xy (refl x) e e).elim id id
  · exact fun sym => weaker R (.inl sym)

end Frames

namespace Admissible
open Varying

-- A toy fragment with one individual and two mutually accessible
-- worlds. Properties are required to be invariant between worlds.
def rigid : Domain Bool Unit := fun p => ∀ w v, p () w ↔ p () v
def evaluate : Positive Bool Unit := fun p w => p () w

theorem rigid_model :
    Postulates rigid everywhere Tests.allR evaluate ∧ B Tests.allR ∧
    ¬ Diagonal Tests.allR ∧ ¬ Collapse Tests.allR := by
  have g : ∀ w, god rigid evaluate () w := fun _ _ _ h => h
  have n : ∀ w, nec rigid everywhere Tests.allR () w :=
    fun w _ ok essential v _ => ⟨(), True.intro, (ok w v).mp essential.1⟩
  refine ⟨⟨?_, fun w v => iff_of_true (g w) (g v), fun w v => iff_of_true (n w) (n v),
    fun _ _ _ hn => hn, fun _ _ _ h => h, ?_, g, ?_, n⟩,
    fun _ _ _ => True.intro, ?_, ?_⟩
  · exact fun _ ok w v => not_congr (ok w v)
  · exact fun _ _ _ _ w hp h => h w True.intro () True.intro hp
  · exact fun _ ok w hp v _ => (ok w v).mp hp
  · exact fun d => Bool.noConfusion ((d false true).mp True.intro)
  · exact fun mc => Bool.noConfusion (mc (fun w => w = false) false rfl true True.intro)

end Admissible

end ScottKB

/-! ## An explicit reading of the printed 1970 route (Collected Works III, 403–404)
This reconstruction allows arbitrary conjunctions as suggested in note 1.
It checks the proposed inferences and separately tests the consistency of
the original essence definition. It never uses refutation_k to prove the goal. -/
namespace ScottKB.Original
variable {W I : Type} {R : Access W} {P : Positive W I}

def meet (F : Property W I → Prop) : Property W I :=
  fun x w => ∀ p, F p → p x w

def arbitraryClosure (pos : Positive W I) : Prop :=
  ∀ w F, (∀ p, F p → pos p w) → pos (meet F) w

def negativePersistence (r : Access W) (pos : Positive W I) : Prop :=
  ∀ p w, ¬ pos p w → box r (fun v => ¬ pos p v) w

theorem original_essence (complete : A1b P) (persist : A4 R P)
    {w : W} {x : I} (gx : G P x w) : ess0 R (G P) x w := by
  intro q qx v edge y gy
  have pq : P q w := Classical.byContradiction fun h => gx (neg q) (complete q w h) qx
  exact gy q (persist q w pq v edge)

theorem original_local (complete : A1b P) (persist : A4 R P)
    (positiveE : valid (P (NE0 R))) {w : W} (existsG : ex (G P) w) :
    box R (ex (G P)) w := by
  obtain ⟨x, gx⟩ := existsG
  exact gx (NE0 R) (positiveE w) (G P) (original_essence complete persist gx)

theorem modal_step (localRule : ∀ w, ex (G P) w → box R (ex (G P)) w)
    (sym : B R) (w : W) (possible : dia R (ex (G P)) w) :
    box R (ex (G P)) w := by
  obtain ⟨v, edge, hv⟩ := possible
  have atV : box R (ex (G P)) v := localRule v hv
  have atW : ex (G P) w := atV w (sym w v edge)
  exact localRule w atW

theorem positive_g (closure : arbitraryClosure P) (negative : negativePersistence R P)
    (upward : A2 R P) : valid (P (G P)) := by
  intro w
  let F := fun p => P p w
  have conjunction : P (meet F) w := closure w F (fun _ h => h)
  apply upward (meet F) (G P) w conjunction
  intro v edge x hx p pv
  exact hx p (Classical.byContradiction fun hn => negative p w hn v edge pv)

theorem compatibility (closure : arbitraryClosure P) (exclusive : A1a P)
    (negative : negativePersistence R P) (upward : A2 R P) :
    valid (dia R (ex (G P))) :=
  fun w => positive_possible exclusive upward (G P) w (positive_g closure negative upward w)

theorem intended_route (closure : arbitraryClosure P) (exclusive : A1a P)
    (complete : A1b P) (persist : A4 R P) (negative : negativePersistence R P)
    (positiveE : valid (P (NE0 R))) (upward : A2 R P) (sym : B R) :
    valid (box R (ex (G P))) :=
  fun w => modal_step (fun _ => original_local complete persist positiveE) sym w
    (compatibility closure exclusive negative upward w)

end ScottKB.Original

end Philosophy.Arguments.Ontological
