module

public import Std

/-!
# Gödel — Incompleteness

Which properties of a theory’s own account of proof prevent it from proving its consistency
sentence?
-/

@[expose] public section
namespace Philosophy.Arguments.Incompleteness

/-!
# Incompleteness, reflection and the formal consistency sentence

The propositional core is Hilbert-style. A token of S is an object-language
formula. Provability is a proposition in Lean. The embedded provability
predicate and its negation are formulas again. No assumption identifies
the two levels. The concrete HF coding proofs are replayed in Isabelle.
-/

namespace Reconstruction

structure System (S : Type) where
  bottom : S
  imp : S → S → S
  box : S → S
  proves : S → Prop
  mp : ∀ {a b}, proves (imp a b) → proves a → proves b
  k : ∀ a b, proves (imp a (imp b a))
  s : ∀ a b c, proves (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  absurd : ∀ a, proves (imp bottom a)

variable {S : Type} {T : System S} {a b c g : S}

namespace System

def neg (T : System S) (a : S) : S := T.imp a T.bottom
def con (T : System S) : S := T.neg (T.box T.bottom)
def Consistent (T : System S) : Prop := ¬ T.proves T.bottom
def Independent (T : System S) (a : S) : Prop :=
  ¬ T.proves a ∧ ¬ T.proves (T.neg a)
def Entails (T : System S) (a b : S) : Prop := T.proves (T.imp a b)
def Equiv (T : System S) (a b : S) : Prop := T.Entails a b ∧ T.Entails b a
def Fixed (T : System S) (g a : S) : Prop := T.Equiv g (T.imp (T.box g) a)
def Diagonal (T : System S) : Prop := ∀ a, ∃ g, T.Fixed g a

def H1 (T : System S) : Prop := ∀ a, T.proves a → T.proves (T.box a)
def H2 (T : System S) : Prop :=
  ∀ a b, T.Entails (T.box (T.imp a b)) (T.imp (T.box a) (T.box b))
def H3 (T : System S) : Prop := ∀ a, T.Entails (T.box a) (T.box (T.box a))
def Reflects (T : System S) : Prop := ∀ a, T.proves (T.box a) → T.proves a
def ClassicalNeg (T : System S) : Prop :=
  ∀ a, T.proves (T.neg (T.neg a)) → T.proves a

theorem lift (x : T.proves a) (b : S) : T.Entails b a :=
  T.mp (T.k a b) x

theorem apply_at (xy : T.Entails a (T.imp b c)) (x : T.Entails a b) : T.Entails a c :=
  T.mp (T.mp (T.s a b c) xy) x

theorem identity (T : System S) (a : S) : T.Entails a a :=
  apply_at (T.k a (T.imp a a)) (T.k a a)

theorem compose (ab : T.Entails a b) (bc : T.Entails b c) : T.Entails a c :=
  apply_at (lift bc a) ab

theorem precompose (ab : T.Entails a b) (c : S) :
    T.Entails (T.imp b c) (T.imp a c) :=
  apply_at (compose (T.k (T.imp b c) a) (T.s a b c)) (lift ab (T.imp b c))

theorem map_box (h1 : T.H1) (h2 : T.H2) (ab : T.Entails a b) :
    T.Entails (T.box a) (T.box b) :=
  T.mp (h2 a b) (h1 _ ab)

end System

/-! ### The substitution argument

An open expression with one place for a code is a template. The function
self takes the code of a template to the code of the result of filling its
place with its own code. Representability suffices for this construction.
-/
structure Coding (T : System S) (Code Template : Type) where
  quote : S → Code
  name : Template → Code
  fill : Template → Code → S
  self : Code → Code
  proofClaim : Code → S
  computes : ∀ t, self (name t) = quote (fill t (name t))
  interprets : ∀ f, proofClaim (quote f) = T.box f

variable {Code Template : Type}

def Represents (D : Coding T Code Template) (f : Code → S) : Prop :=
  ∃ t, ∀ c, T.Equiv (D.fill t c) (f (D.self c))

theorem diagonal_lemma (D : Coding T Code Template) (f : Code → S)
    (rep : Represents D f) : ∃ d, T.Equiv d (f (D.quote d)) := by
  obtain ⟨t, h⟩ := rep
  exact ⟨D.fill t (D.name t), by rw [← D.computes]; exact h _⟩

theorem diagonal_from_coding (D : Coding T Code Template)
    (rep : ∀ a, Represents D (fun x => T.imp (D.proofClaim x) a)) : T.Diagonal := by
  intro a
  obtain ⟨g, h⟩ := diagonal_lemma D _ (rep a)
  change T.Equiv g (T.imp (D.proofClaim (D.quote g)) a) at h
  rw [D.interprets] at h
  exact ⟨g, h⟩

/-! ### First theorem. Distinguish proof, refutation and truth. -/

theorem first_half (h1 : T.H1) (cons : T.Consistent) (d : T.Fixed g T.bottom) :
    ¬ T.proves g :=
  fun pg => cons (T.mp (T.mp d.1 pg) (h1 g pg))

-- Only this direction below needs double-negation elimination.
theorem refuted_iff_box (dn : T.ClassicalNeg) (d : T.Fixed g T.bottom) :
    T.proves (T.neg g) ↔ T.proves (T.box g) := by
  constructor
  · intro ng
    exact dn (T.box g) (System.compose d.2 ng)
  · intro bg
    exact System.apply_at d.1 (System.lift bg g)

theorem independence_iff_reflection (h1 : T.H1) (dn : T.ClassicalNeg)
    (cons : T.Consistent) (d : T.Fixed g T.bottom) :
    T.Independent g ↔ (T.proves (T.box g) → T.proves g) := by
  have no := first_half h1 cons d
  have eq := refuted_iff_box dn d
  exact ⟨fun ind bg => (ind.2 (eq.mpr bg)).elim,
    fun reflects => ⟨no, fun ng => no (reflects (eq.mp ng))⟩⟩

-- A standard interpretation is additional data. Soundness and correctness
-- of the internal proof claim are separate hypotheses.
structure Interpretation (T : System S) where
  trueIn : S → Prop
  falsehood : ¬ trueIn T.bottom
  arrow : ∀ a b, trueIn (T.imp a b) ↔ (trueIn a → trueIn b)
  sound : ∀ a, T.proves a → trueIn a
  accurate : ∀ a, trueIn (T.box a) ↔ T.proves a

theorem external_reflection (m : Interpretation T) : T.Reflects :=
  fun a p => (m.accurate a).mp (m.sound _ p)

theorem true_and_independent (m : Interpretation T) (d : T.Fixed g T.bottom) :
    m.trueIn g ∧ T.Independent g := by
  have no : ¬ T.proves g := fun h =>
    m.falsehood ((m.arrow _ _).mp (m.sound _ (T.mp d.1 h)) ((m.accurate g).mpr h))
  have ng : m.trueIn (T.neg (T.box g)) :=
    (m.arrow _ _).mpr fun h => (no ((m.accurate _).mp h)).elim
  have yes := (m.arrow _ _).mp (m.sound _ d.2) ng
  exact ⟨yes, no, fun h => m.falsehood ((m.arrow _ _).mp (m.sound _ h) yes)⟩

/-! ### A syntactic route using numeral instances

The predicate family below need only contain proof tests. The restricted
omega-consistency condition is required only for that family.
-/
structure Certificates (T : System S) where
  checked : S → Nat → Prop
  test : S → Nat → S
  exactness : ∀ f, T.proves f ↔ ∃ n, checked f n
  accept : ∀ f n, checked f n → T.proves (test f n)
  reject : ∀ f n, ¬ checked f n → T.proves (T.neg (test f n))
  introduce : ∀ f n, T.Entails (test f n) (T.box f)

def OmegaOnTests (C : Certificates T) : Prop :=
  ∀ f, (∀ n, T.proves (T.neg (C.test f n))) → ¬ T.proves (T.box f)

theorem certificates_h1 (C : Certificates T) : T.H1 := by
  intro f p
  obtain ⟨n, ok⟩ := (C.exactness f).mp p
  exact T.mp (C.introduce f n) (C.accept f n ok)

theorem omega_iff_reflects (C : Certificates T) (cons : T.Consistent) :
    OmegaOnTests C ↔ T.Reflects := by
  constructor
  · intro omega f b
    apply Classical.byContradiction
    intro bad
    exact omega f (fun n => C.reject f n (fun h => bad ((C.exactness f).mpr ⟨n, h⟩))) b
  · intro reflects f allNeg b
    obtain ⟨n, ok⟩ := (C.exactness f).mp (reflects f b)
    exact cons (T.mp (allNeg n) (C.accept f n ok))

theorem first_by_tests (C : Certificates T) (cons : T.Consistent)
    (omega : OmegaOnTests C) (dn : T.ClassicalNeg) (d : T.Fixed g T.bottom) :
    T.Independent g :=
  (independence_iff_reflection (certificates_h1 C) dn cons d).mpr
    ((omega_iff_reflects C cons).mp omega g)

/-! ### Löb and the second theorem

These proofs do not use a truth predicate or either reflection assumption.
The key implication is internal. It also works when the theory is inconsistent.
-/
theorem boxed_fixed_point (h1 : T.H1) (h2 : T.H2) (h3 : T.H3) (d : T.Fixed g a) :
    T.Entails (T.box g) (T.box a) :=
  System.apply_at (System.compose (System.map_box h1 h2 d.1) (h2 (T.box g) a)) (h3 g)

theorem fixed_entailed (h1 : T.H1) (h2 : T.H2) (h3 : T.H3) (d : T.Fixed g a) :
    T.Entails (T.imp (T.box a) a) g :=
  System.compose (System.precompose (boxed_fixed_point h1 h2 h3 d) a) d.2

theorem goedel_iff_consistency (h1 : T.H1) (h2 : T.H2) (h3 : T.H3)
    (d : T.Fixed g T.bottom) : T.Equiv g T.con :=
  ⟨System.compose d.1
      (System.precompose (System.map_box h1 h2 (T.absurd g)) T.bottom),
    fixed_entailed h1 h2 h3 d⟩

theorem loeb_axiom (h1 : T.H1) (h2 : T.H2) (h3 : T.H3) (d : T.Fixed g a) :
    T.Entails (T.box (T.imp (T.box a) a)) (T.box a) :=
  System.compose (System.map_box h1 h2 (fixed_entailed h1 h2 h3 d))
    (boxed_fixed_point h1 h2 h3 d)

theorem loeb (h1 : T.H1) (h2 : T.H2) (h3 : T.H3) (d : T.Fixed g a) :
    T.proves (T.imp (T.box a) a) ↔ T.proves a :=
  ⟨fun h => T.mp h (T.mp (loeb_axiom h1 h2 h3 d) (h1 _ h)),
    fun h => System.lift h (T.box a)⟩

theorem second (h1 : T.H1) (h2 : T.H2) (h3 : T.H3)
    (d : T.Fixed g T.bottom) : ¬ T.proves T.con ↔ T.Consistent :=
  not_congr (loeb h1 h2 h3 d)

theorem cannot_prove_unprovability (h1 : T.H1) (h2 : T.H2) (h3 : T.H3)
    (d : T.Fixed g T.bottom) (cons : T.Consistent) (a : S) :
    ¬ T.proves (T.neg (T.box a)) :=
  fun h => (second h1 h2 h3 d).mpr cons
    (System.compose (System.map_box h1 h2 (T.absurd a)) h)

/-! ### A nontrivial model for the entire abstract fragment

At stage n a box checks exactly the earlier stages. Each formula carries
a finite cutoff beyond which it has its eventual truth value. A theorem
holds at all stages, including the early ones. This model illustrates the
rules, and makes no claim to be a theory of arithmetic.
-/
namespace Stages

structure Sentence where
  run : Nat → Prop
  limit : Prop
  cutoff : Nat
  stable : ∀ n, cutoff ≤ n → (run n ↔ limit)

def constant (p : Prop) : Sentence :=
  ⟨fun _ => p, p, 0, fun _ _ => Iff.rfl⟩

def arrow (a b : Sentence) : Sentence where
  run := fun n => a.run n → b.run n
  limit := a.limit → b.limit
  cutoff := max a.cutoff b.cutoff
  stable n hn := by
    rw [a.stable n (Nat.le_trans (Nat.le_max_left ..) hn),
        b.stable n (Nat.le_trans (Nat.le_max_right ..) hn)]

def allStages (a : Sentence) := ∀ n, a.run n

def earlier (a : Sentence) : Sentence where
  run := fun n => ∀ k, k < n → a.run k
  limit := allStages a
  cutoff := a.cutoff + 1
  stable n hn := by
    constructor
    · intro h k
      by_cases lt : k < a.cutoff
      · exact h k (Nat.lt_trans lt hn)
      · have st := a.stable a.cutoff (Nat.le_refl _)
        exact (a.stable k (Nat.le_of_not_gt lt)).mpr (st.mp (h a.cutoff hn))
    · exact fun h k _ => h k

def logic : System Sentence where
  bottom := constant False
  imp := arrow
  box := earlier
  proves := allStages
  mp := fun ab a n => ab n (a n)
  k := fun _ _ _ x _ => x
  s := fun _ _ _ _ h k a => h a (k a)
  absurd := fun _ _ h => h.elim

theorem consistent : logic.Consistent := fun h => h 0

theorem dn : logic.ClassicalNeg :=
  fun _ h n => Classical.byContradiction (h n)

theorem derivability : logic.H1 ∧ logic.H2 ∧ logic.H3 :=
  ⟨fun _ h _ k _ => h k, fun _ _ _ ab a k hk => ab k hk (a k hk),
    fun _ _ h _ hk l hl => h l (Nat.lt_trans hl hk)⟩

def semantics : Interpretation logic where
  trueIn := Sentence.limit
  falsehood := fun h => h
  arrow := fun _ _ => Iff.rfl
  sound := fun a h => (a.stable a.cutoff (Nat.le_refl _)).mp (h a.cutoff)
  accurate := fun _ => Iff.rfl

-- A certificate gives the declared cutoff, checks the finite prefix and
-- the eventual value. Falsity of a proposed certificate is also testable
-- in the abstract logic by a constant formula.
def check (a : Sentence) (n : Nat) : Prop :=
  n = a.cutoff ∧ a.limit ∧ ∀ k, k < n → a.run k

theorem certificate_valid {a : Sentence} {n : Nat} (h : check a n) : allStages a := by
  intro k
  by_cases hk : k < n
  · exact h.2.2 _ hk
  · have ge := Nat.le_of_not_gt hk
    rw [h.1] at ge
    exact (a.stable _ ge).mpr h.2.1

def proofs : Certificates logic where
  checked := check
  test := fun a n => constant (check a n)
  exactness := fun a => ⟨fun p => ⟨a.cutoff, rfl, semantics.sound _ p,
    fun k _ => p k⟩, fun ⟨_, h⟩ => certificate_valid h⟩
  accept := fun _ _ h _ => h
  reject := fun _ _ h _ => h
  introduce := fun _ _ _ h k _ => certificate_valid h k

theorem omega_on_tests : OmegaOnTests proofs :=
  (omega_iff_reflects proofs consistent).mpr (external_reflection semantics)

def localReflection (a : Sentence) := arrow (earlier a) a

-- Finite induction is what makes self-application representable here.
theorem box_reflection (a : Sentence) (n : Nat) :
    (earlier (localReflection a)).run n ↔ (earlier a).run n := by
  constructor
  · intro h
    induction n with
    | zero =>
      intro k hk
      exact (Nat.not_lt_zero _ hk).elim
    | succ n ih =>
      have atN : (earlier a).run n :=
        ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      intro k hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with eq | lt
      · subst k
        exact h n (Nat.lt_succ_self n) atN
      · exact atN k lt
  · exact fun h k hk _ => h k hk

-- Distinguish codes for completed sentences from codes for templates.
-- Their contents are semantic values, not a numerical Gödel numbering.
def content : Sum Sentence Sentence → Sentence
  | .inl f => f
  | .inr f => f

def coding : Coding logic (Sum Sentence Sentence) Sentence where
  quote := Sum.inl
  name := Sum.inr
  fill := fun a c => arrow (earlier (content c)) a
  self := fun c => .inl (localReflection (content c))
  proofClaim := fun c => earlier (content c)
  computes := fun _ => rfl
  interprets := fun _ => rfl

theorem represent (a : Sentence) :
    Represents coding (fun x => logic.imp (coding.proofClaim x) a) := by
  refine ⟨a, fun c => ⟨?_, ?_⟩⟩
  · exact fun n h p => h ((box_reflection (content c) n).mp p)
  · exact fun n h p => h ((box_reflection (content c) n).mpr p)

theorem diagonal : logic.Diagonal := diagonal_from_coding coding represent

theorem consistency_fixed : logic.Fixed logic.con logic.bottom := by
  have eq := box_reflection logic.bottom
  exact ⟨fun n h p => h ((eq n).mp p), fun n h p => h ((eq n).mpr p)⟩

theorem consistency_stages (n : Nat) : logic.con.run n ↔ 0 < n := by
  constructor
  · intro h
    cases n with
    | zero => exact (h (fun _ hk => (Nat.not_lt_zero _ hk).elim)).elim
    | succ n => exact Nat.zero_lt_succ n
  · exact fun hn h => h 0 hn

theorem compatible :
    logic.Consistent ∧ logic.H1 ∧ logic.H2 ∧ logic.H3 ∧ logic.Diagonal ∧
    logic.Reflects ∧ semantics.trueIn logic.con ∧ logic.Independent logic.con :=
  ⟨consistent, derivability.1, derivability.2.1, derivability.2.2, diagonal,
    external_reflection semantics, true_and_independent semantics consistency_fixed⟩

end Stages

/-! ### Rosser's change of sentence

Compare proof numbers. For every proof of r there must be a proof of its
negation with code at most as large. Thus either purported proof can be
answered using only finitely many numeral tests. The argument has no
rule taking an infinite family of proved instances to a universal proof.
-/
namespace Rosser

-- A finite disjunction in the classical encoding a ∨ b = (¬ a → b).
def through (T : System S) (p : Nat → S) : Nat → S
  | 0 => p 0
  | n+1 => T.imp (T.neg (p (n+1))) (through T p n)

-- Free x is arbitrary. At x, offered f means x is a proof of f, and
-- answered f means a proof of f has code ≤ x. Lower n means n ≤ x.
-- Specialization instantiates the universal comparison at a numeral.
-- Generalization discharges x only after a uniform implication is proved.
structure OrderRules (C : Certificates T) where
  offered : S → S
  answered : S → S
  equal : Nat → S
  lower : Nat → S
  comparison : S → S → S
  zero : T.proves (lower 0)
  next : ∀ n, T.Entails (lower n) (T.imp (T.neg (equal n)) (lower (n+1)))
  substitute : ∀ f n, T.Entails (offered f) (T.imp (equal n) (C.test f n))
  useWitness : ∀ f n, T.Entails (C.test f n) (T.imp (lower n) (answered f))
  specialize : ∀ f g n, T.proves (comparison f g) →
    T.Entails (C.test f n) (through T (C.test g) n)
  generalize : ∀ f g, T.Entails (offered f) (answered g) → T.proves (comparison f g)

variable {C : Certificates T}

theorem reject_all (C : Certificates T) (h : ¬ T.proves a) (n : Nat) :
    T.proves (T.neg (C.test a n)) :=
  C.reject a n fun p => h ((C.exactness _).mpr ⟨n, p⟩)

theorem no_finite_answer (C : Certificates T) (cons : T.Consistent)
    (h : ¬ T.proves a) (n : Nat) : ¬ T.proves (through T (C.test a) n) := by
  induction n with
  | zero => exact fun p => cons (T.mp (reject_all C h 0) p)
  | succ n ih => exact fun p => ih (T.mp p (reject_all C h (n+1)))

theorem beyond (B : OrderRules C) (h : ¬ T.proves a) (n : Nat) :
    T.Entails (B.offered a) (B.lower n) := by
  induction n with
  | zero => exact System.lift B.zero _
  | succ n ih =>
    have contr : T.Entails (T.imp (B.equal n) (C.test a n)) (T.neg (B.equal n)) :=
      T.mp (T.s _ _ _) (System.lift (reject_all C h n) _)
    exact System.apply_at (System.compose ih (B.next n))
      (System.compose (B.substitute a n) contr)

theorem rosser (B : OrderRules C) (cons : T.Consistent)
    (d : T.Equiv g (B.comparison g (T.neg g))) : T.Independent g := by
  have no : ¬ T.proves g := by
    intro h
    obtain ⟨n, proof⟩ := (C.exactness g).mp h
    have nneg : ¬ T.proves (T.neg g) := fun ng => cons (T.mp ng h)
    have hit := B.specialize _ _ n (T.mp d.1 h)
    exact no_finite_answer C cons nneg n (T.mp hit (C.accept g n proof))
  refine ⟨no, ?_⟩
  intro ng
  obtain ⟨n, proof⟩ := (C.exactness _).mp ng
  have finish : T.Entails (B.lower n) (B.answered (T.neg g)) :=
    T.mp (B.useWitness _ n) (C.accept _ n proof)
  exact no (T.mp d.2 (B.generalize _ _ (System.compose (beyond B no n) finish)))

end Rosser

def pointwise {W : Type} (op : (W → Prop) → (W → Prop)) : System (W → Prop) where
  bottom := fun _ => False
  imp := fun a b w => a w → b w
  box := op
  proves := fun a => ∀ w, a w
  mp := fun ab a w => ab w (a w)
  k := fun _ _ _ x _ => x
  s := fun _ _ _ _ h k x => h x (k x)
  absurd := fun _ _ h => h.elim

/-! A realization of the Rosser rules. Ordinary proof numbers are natural
numbers. Quantification in each row also sees a final point beyond every
numeral. The rows disagree about the evidence seen at that point. This
tests the order and substitution rules only, with no arithmetic intended.
-/
namespace OrderExample
abbrev W := Bool × Option Nat
abbrev Formula := W → Prop

def verified (f : Formula) (n : Nat) : Prop := n = 0 ∧ ∀ w, f w

def offered (f : Formula) : Formula
  | (_, some n) => verified f n
  | (b, none) => b = true ∧ f (false, none)

def existsProof (f : Formula) (w : W) := ∃ x, offered f (w.1, x)
abbrev logic := pointwise existsProof

def tests : Certificates logic where
  checked := verified
  test := fun f n _ => verified f n
  exactness := fun _ => ⟨fun h => ⟨0, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  accept := fun _ _ h _ => h
  reject := fun _ _ h _ => h
  introduce := fun _ n _ h => ⟨some n, h⟩

def lower (n : Nat) : Formula
  | (_, some k) => n ≤ k
  | (_, none) => True

def answered (f : Formula) : Formula
  | (_, some n) => ∃ k, k ≤ n ∧ verified f k
  | (b, none) => existsProof f (b, none)

def comparison (f g : Formula) (w : W) :=
  ∀ x, offered f (w.1, x) → answered g (w.1, x)

theorem bounded {f : Formula} {k n : Nat} (ok : verified f k)
    (le : k ≤ n) (w : W) : Rosser.through logic (tests.test f) n w := by
  induction n with
  | zero => exact ⟨rfl, ok.2⟩
  | succ n ih =>
    intro hn
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst k
      exact (hn ok).elim
    · exact ih (Nat.le_of_lt_succ lt)

def rules : Rosser.OrderRules tests where
  offered := offered
  answered := answered
  equal := fun n w => w.2 = some n
  lower := lower
  comparison := comparison
  zero := by
    rintro ⟨_, _ | k⟩
    · exact True.intro
    · exact Nat.zero_le k
  next := by
    rintro n ⟨_, _ | k⟩ le ne
    · exact True.intro
    · exact Nat.lt_of_le_of_ne le (fun eq => ne (congrArg some eq.symm))
  substitute := by
    rintro f n ⟨b, x⟩ p h
    change x = some n at h
    subst x
    exact p
  useWitness := by
    rintro f n ⟨b, _ | k⟩ p ge
    · exact ⟨some n, p⟩
    · exact ⟨n, ge, p⟩
  specialize := by
    intro f g n h w p
    obtain ⟨k, le, ok⟩ := h w (some n) p
    exact bounded ok le w
  generalize := fun _ _ h w x => h (w.1, x)

def sentence (w : W) := w.1 = false

theorem fixed : logic.Equiv sentence (rules.comparison sentence (logic.neg sentence)) := by
  constructor
  · rintro ⟨b, v⟩ h (_ | n) p
    · exact Bool.noConfusion (p.1.symm.trans h)
    · exact Bool.noConfusion (p.2 (true, none))
  · rintro ⟨b, v⟩ h
    cases b
    · rfl
    · obtain ⟨x, p⟩ := h none ⟨rfl, rfl⟩
      cases x with
      | none => exact (p.2 rfl).elim
      | some n => exact (p.2 (false, none) rfl).elim

theorem example_independent : logic.Independent sentence :=
  Rosser.rosser rules (fun h => h (false, none)) fixed

end OrderExample

/-! ### Countermodels separating the abstract hypotheses

Every system below has the same two evaluation points and validates
classical propositional logic. Vary only the interpretation of the box.
-/
namespace Tests

abbrev Formula := Bool → Prop
abbrev Operator := Formula → Formula

abbrev theory (op : Operator) : System Formula := pointwise op

theorem consistent (op : Operator) : (theory op).Consistent := fun h => h false

theorem dn (op : Operator) : (theory op).ClassicalNeg :=
  fun _ h w => Classical.byContradiction (h w)

theorem fixed_iff (op : Operator) (d a : Formula) :
    (theory op).Fixed d a ↔ ∀ w, d w ↔ (op d w → a w) :=
  ⟨fun ⟨f, g⟩ w => ⟨f w, g w⟩, fun h =>
    ⟨fun w => (h w).mp, fun w => (h w).mpr⟩⟩

-- A box which always holds satisfies the three derivability conditions.
-- It reflects no distinction between a theorem and a refuted sentence.
def always : Operator := fun _ _ => True
def noProof : Operator := fun _ _ => False
def swapped : Operator := fun f w => f (!w)
def disjunctive : Operator := fun f w => f true ∨ (w = true ∧ f false)

theorem always_complies :
    (theory always).H1 ∧ (theory always).H2 ∧ (theory always).H3 ∧
    (theory always).Diagonal :=
  ⟨fun _ _ _ => True.intro, fun _ _ _ _ _ => True.intro, fun _ _ _ => True.intro,
    fun a => ⟨a, fun _ h _ => h, fun _ h => h True.intro⟩⟩

-- Individual proof tests still classify each numeral correctly.
-- The aggregate claim that a proof exists is where correctness fails.
def finiteTests : Certificates (theory always) where
  checked := fun f n => n = 0 ∧ ∀ w, f w
  test := fun f n _ => n = 0 ∧ ∀ w, f w
  exactness := fun _ => ⟨fun h => ⟨0, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  accept := fun _ _ h _ => h
  reject := fun _ _ h _ => h
  introduce := fun _ _ _ _ => True.intro

theorem refutable_fixed_point :
    (theory always).Consistent ∧ (theory always).Diagonal ∧
    (theory always).H1 ∧ (theory always).H2 ∧ (theory always).H3 ∧
    ¬ OmegaOnTests finiteTests ∧
    ∃ g, (theory always).Fixed g (theory always).bottom ∧
      (theory always).proves ((theory always).neg g) := by
  obtain ⟨one, two, three, diag⟩ := always_complies
  refine ⟨consistent _, diag, one, two, three, ?_, (fun _ => False), ?_, ?_⟩
  · intro h
    exact consistent _ ((omega_iff_reflects finiteTests (consistent _)).mp h _
      (fun _ => True.intro))
  · exact ⟨fun _ h _ => h, fun _ h => h True.intro⟩
  · exact fun _ h => h

theorem omit_h1 :
    ¬ (theory noProof).H1 ∧ (theory noProof).H2 ∧ (theory noProof).H3 ∧
    (theory noProof).Diagonal ∧ (theory noProof).proves (theory noProof).con :=
  ⟨fun h => h (fun _ => True) (fun _ => True.intro) true, fun _ _ _ h _ => h,
    fun _ _ h => h, fun _ => ⟨fun _ => True, fun _ _ h => h.elim,
      fun _ _ => True.intro⟩, fun _ h => h⟩

-- This operator preserves provability and positive introspection.
-- It fails to combine the two premises of modus ponens inside the box.
theorem omit_h2 :
    (theory disjunctive).H1 ∧ ¬ (theory disjunctive).H2 ∧ (theory disjunctive).H3 ∧
    (theory disjunctive).Diagonal ∧
    (theory disjunctive).proves (theory disjunctive).con := by
  refine ⟨fun _ h _ => .inl (h true), ?_, ?_, ?_, ?_⟩
  · intro h
    have bad := h (fun w => w = false) (fun _ => False) true
      (.inl (fun h => Bool.noConfusion h)) (.inr ⟨rfl, rfl⟩)
    exact bad.elim id (fun e => e.2)
  · intro a w h
    exact .inl (h.elim Or.inl (fun e => .inr ⟨rfl, e.2⟩))
  · intro a
    by_cases atTrue : a true
    · exact ⟨a, fun _ h _ => h, fun _ h => h (.inl atTrue)⟩
    · refine ⟨fun w => w = false, (fixed_iff _ _ _).mpr ?_⟩
      intro w
      cases w <;> simp [disjunctive, atTrue]
  · exact fun _ h => h.elim id (fun e => e.2)

-- The normal box on the two-cycle. External reflection also holds,
-- but transitivity and hence positive introspection fail.
theorem omit_h3 :
    (theory swapped).H1 ∧ (theory swapped).H2 ∧ ¬ (theory swapped).H3 ∧
    (theory swapped).Diagonal ∧ (theory swapped).Reflects ∧
    (theory swapped).proves (theory swapped).con := by
  refine ⟨fun _ h _ => h _, fun _ _ _ h => h, ?_, ?_, ?_, fun _ h => h⟩
  · intro h
    exact Bool.noConfusion (h (fun w => w = false) true rfl)
  · intro a
    by_cases atTrue : a true
    · refine ⟨a, (fixed_iff _ _ _).mpr ?_⟩
      intro w
      cases w <;> simp [swapped, atTrue]
    · refine ⟨fun w => w = false, (fixed_iff _ _ _).mpr ?_⟩
      intro w
      cases w <;> simp [swapped, atTrue]
  · intro a h w
    cases w
    · exact h true
    · exact h false

theorem omit_diagonal :
    (theory id).H1 ∧ (theory id).H2 ∧ (theory id).H3 ∧
    ¬ (theory id).Diagonal ∧ (theory id).proves (theory id).con := by
  refine ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ h => h, ?_, fun _ h => h⟩
  intro d
  obtain ⟨g, f⟩ := d (theory id).bottom
  have bad : g false ↔ ¬ g false := (fixed_iff _ _ _).mp f false
  exact iff_not_self bad

end Tests

/-! ### Exact scope among four specified switches

This necessity statement ranges over the abstract systems above.
It does not assert independence for arithmetical proof predicates.
-/

structure Selection where
  one : Prop
  two : Prop
  three : Prop
  diag : Prop

structure Keeps (s : Selection) (T : System S) : Prop where
  one : s.one → T.H1
  two : s.two → T.H2
  three : s.three → T.H3
  diag : s.diag → T.Diagonal

def ForcesSecond (s : Selection) : Prop :=
  ∀ {S : Type} {T : System S}, Keeps s T → T.Consistent → ¬ T.proves T.con

open Tests in
theorem exact_hypotheses (s : Selection) :
    ForcesSecond s ↔ s.one ∧ s.two ∧ s.three ∧ s.diag := by
  constructor
  · intro force
    obtain ⟨_, b, c, d, h⟩ := omit_h1
    obtain ⟨e, _, f, g, i⟩ := omit_h2
    obtain ⟨j, k, _, l, _, m⟩ := omit_h3
    obtain ⟨n, o, p, _, q⟩ := omit_diagonal
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Classical.byContradiction <;> intro missing
    · exact force ⟨fun h => (missing h).elim, fun _ => b, fun _ => c, fun _ => d⟩
        (consistent noProof) h
    · exact force ⟨fun _ => e, fun h => (missing h).elim, fun _ => f, fun _ => g⟩
        (consistent disjunctive) i
    · exact force ⟨fun _ => j, fun _ => k, fun h => (missing h).elim, fun _ => l⟩
        (consistent swapped) m
    · exact force ⟨fun _ => n, fun _ => o, fun _ => p, fun h => (missing h).elim⟩
        (consistent id) q
  · rintro ⟨a, b, c, d⟩ _ T keeps cons
    obtain ⟨_, fix⟩ := keeps.diag d T.bottom
    exact (second (keeps.one a) (keeps.two b) (keeps.three c) fix).mpr cons

/-! Why the two-world search cannot realize the stronger package
with external reflection. There must be infinitely many inequivalent
sentences already among the iterated boxes of falsity. -/
theorem strict_hierarchy (h1 : T.H1) (h2 : T.H2) (h3 : T.H3)
    (diag : T.Diagonal) (refl : T.Reflects) (cons : T.Consistent) :
    ∃ b : Nat → S, b 0 = T.bottom ∧ (∀ n, b (n+1) = T.box (b n)) ∧
      (∀ n, ¬ T.proves (b n)) ∧
      ∀ i j, i < j → T.Entails (b i) (b j) ∧ ¬ T.Entails (b j) (b i) := by
  let b : Nat → S := Nat.rec T.bottom (fun _ a => T.box a)
  have unproved : ∀ n, ¬ T.proves (b n) := by
    intro n
    induction n with
    | zero => exact cons
    | succ n ih => exact fun p => ih (refl (b n) p)
  have step : ∀ j, T.Entails (b j) (b (j+1)) := by
    intro j
    cases j with
    | zero => exact T.absurd _
    | succ j => exact h3 (b j)
  have up : ∀ i j, i ≤ j → T.Entails (b i) (b j) := by
    intro i j le
    induction j with
    | zero =>
      have e := Nat.eq_zero_of_le_zero le
      subst i
      exact T.identity _
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le le with e | lt
      · subst i
        exact T.identity _
      · exact System.compose (ih (Nat.le_of_lt_succ lt)) (step j)
  refine ⟨b, rfl, fun _ => rfl, unproved, fun i j lt => ⟨up i j (Nat.le_of_lt lt), ?_⟩⟩
  intro back
  obtain ⟨g, d⟩ := diag (b i)
  exact unproved i ((loeb h1 h2 h3 d).mp (System.compose (up (i+1) j lt) back))

end Reconstruction

end Philosophy.Arguments.Incompleteness
end
