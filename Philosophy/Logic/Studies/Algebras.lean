module

public import Init

/-!
# Matrix consequence, replacement and pairing

A formula has one unary and one binary constructor. A matrix supplies their
interpretations and says which values count as designated. Consequence tests
all assignments, even when the premises are given by an infinite predicate.

The first study identifies the greatest congruence compatible with designation
and tests a proposed reduction of a four-valued matrix. The second takes a
fragment of the matrix semantics of meet-combination. Each constructor pairs
two operations of the same arity. No embeddings of the full languages or
proof-theoretic preservation results are assumed.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Algebras

variable {A B : Type}

structure Matrix (A : Type) where
  designated : A → Prop
  unary : A → A
  binary : A → A → A

inductive Formula where
  | atom (n : Nat)
  | neg (p : Formula)
  | combine (p q : Formula)
open Formula

def eval (M : Matrix A) (v : Nat → A) : Formula → A
  | atom i => v i
  | neg p => M.unary (eval M v p)
  | combine p q => M.binary (eval M v p) (eval M v q)

abbrev Premises := Formula → Prop

def accepts (M : Matrix A) (v : Nat → A) (Γ : Premises) : Prop :=
  ∀ p, Γ p → M.designated (eval M v p)

def entails (M : Matrix A) (Γ : Premises) (q : Formula) : Prop :=
  ∀ v, accepts M v Γ → M.designated (eval M v q)

def satisfiable (M : Matrix A) (Γ : Premises) : Prop :=
  ∃ v, accepts M v Γ

/-- A context has one hole. Each side input may be any parameter of the algebra. -/
inductive Context (A : Type) where
  | hole
  | unary (c : Context A)
  | left (c : Context A) (b : A)
  | right (a : A) (c : Context A)

def plug (M : Matrix A) : Context A → A → A
  | .hole, x => x
  | .unary c, x => M.unary (plug M c x)
  | .left c b, x => M.binary (plug M c x) b
  | .right a c, x => M.binary a (plug M c x)

/-- Two values survive exactly the same tests of designation. -/
def leibniz (M : Matrix A) (x y : A) : Prop :=
  ∀ c, M.designated (plug M c x) ↔ M.designated (plug M c y)

structure Compatible (M : Matrix A) (R : A → A → Prop) : Prop where
  equiv : Equivalence R
  respects : ∀ {x y}, R x y → (M.designated x ↔ M.designated y)
  unary : ∀ {x y}, R x y → R (M.unary x) (M.unary y)
  binary : ∀ {x y z w}, R x y → R z w → R (M.binary x z) (M.binary y w)

def insert (c d : Context A) : Context A :=
  match c with
  | .hole => d
  | .unary e => .unary (insert e d)
  | .left e b => .left (insert e d) b
  | .right a e => .right a (insert e d)

theorem plug_insert (M : Matrix A) (c d : Context A) (x : A) :
    plug M (insert c d) x = plug M c (plug M d x) := by
  induction c <;> simp only [insert, plug, *]

theorem under_context (M : Matrix A) {x y : A} (h : leibniz M x y) (d : Context A) :
    leibniz M (plug M d x) (plug M d y) := by
  intro c
  rw [← plug_insert, ← plug_insert]
  exact h _

/-- The one-hole tests suffice even for replacing both arguments at once. -/
theorem leibniz_greatest (M : Matrix A) :
    Compatible M (leibniz M) ∧
    ∀ R, Compatible M R → ∀ x y, R x y → leibniz M x y := by
  constructor
  · refine ⟨⟨fun _ _ => Iff.rfl, fun h c => (h c).symm,
      fun h g c => (h c).trans (g c)⟩, fun h => h .hole,
      fun h => under_context M h (.unary .hole), ?_⟩
    intro x y z w h g c
    exact (under_context M h (.left .hole z) c).trans
      (under_context M g (.right y .hole) c)
  · intro R hr x y h c
    apply hr.respects
    induction c with
    | hole => exact h
    | unary _ ih => exact hr.unary ih
    | left _ b ih => exact hr.binary ih (hr.equiv.refl b)
    | right a _ ih => exact hr.binary (hr.equiv.refl a) ih

/-- Each variable independently receives a pair of values. -/
def pair (M : Matrix A) (N : Matrix B) : Matrix (A × B) where
  designated x := M.designated x.1 ∧ N.designated x.2
  unary x := (M.unary x.1, N.unary x.2)
  binary x y := (M.binary x.1 y.1, N.binary x.2 y.2)

theorem eval_pair (M : Matrix A) (N : Matrix B) (v : Nat → A × B) (p : Formula) :
    eval (pair M N) v p =
      (eval M (fun n => (v n).1) p, eval N (fun n => (v n).2) p) := by
  induction p with
  | atom => rfl
  | neg _ ih => rw [eval, ih]; rfl
  | combine _ _ ih jh => rw [eval, ih, jh]; rfl

theorem accepts_pair (M : Matrix A) (N : Matrix B) (v : Nat → A × B) (Γ : Premises) :
    accepts (pair M N) v Γ ↔
      accepts M (fun n => (v n).1) Γ ∧ accepts N (fun n => (v n).2) Γ := by
  unfold accepts
  simp only [eval_pair]
  exact ⟨fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩,
    fun h p hp => ⟨h.1 p hp, h.2 p hp⟩⟩

/-- Lifting a counterexample requires a way to satisfy the other premises.
This formulation needs no decision of satisfiability. -/
theorem pair_criterion (M : Matrix A) (N : Matrix B) (Γ : Premises) (q : Formula) :
    entails (pair M N) Γ q ↔
      (satisfiable N Γ → entails M Γ q) ∧ (satisfiable M Γ → entails N Γ q) := by
  constructor
  · intro h
    have lift (v : Nat → A) (w : Nat → B) (hv : accepts M v Γ) (hw : accepts N w Γ) :
        M.designated (eval M v q) ∧ N.designated (eval N w q) := by
      have good := h (fun n => (v n, w n)) ((accepts_pair ..).mpr ⟨hv, hw⟩)
      rw [eval_pair] at good
      exact good
    constructor
    · rintro ⟨w, hw⟩ v hv
      exact (lift v w hv hw).1
    · rintro ⟨v, hv⟩ w hw
      exact (lift v w hv hw).2
  · intro h v hv
    obtain ⟨l, r⟩ := (accepts_pair ..).mp hv
    rw [eval_pair]
    exact ⟨h.1 ⟨_, r⟩ _ l, h.2 ⟨_, l⟩ _ r⟩

theorem common_consequence (M : Matrix A) (N : Matrix B) (Γ : Premises) (q : Formula)
    (l : satisfiable M Γ) (r : satisfiable N Γ) :
    entails (pair M N) Γ q ↔ entails M Γ q ∧ entails N Γ q := by
  rw [pair_criterion]
  exact ⟨fun h => ⟨h.1 r, h.2 l⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

def classicalAnd : Matrix Bool := ⟨fun b => b = true, (!·), (· && ·)⟩
def classicalOr : Matrix Bool := ⟨fun b => b = true, (!·), (· || ·)⟩

/-- The auxiliary bit changes under the operations but every tag passes. -/
def tagged : Matrix (Bool × Bool) := pair classicalAnd ⟨fun _ => True, (!·), (· || ·)⟩

theorem tag_kernel (x y : Bool × Bool) : leibniz tagged x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    have k : x.1 = true ↔ y.1 = true :=
      ⟨fun a => ((h .hole).mp ⟨a, trivial⟩).1, fun a => ((h .hole).mpr ⟨a, trivial⟩).1⟩
    cases x <;> cases y <;> simp_all
  · apply (leibniz_greatest tagged).2 (fun a b => a.1 = b.1) _ x y
    refine ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_, ?_, ?_⟩
    · intro a b e
      exact and_congr (by rw [e]) Iff.rfl
    · intro a b e
      exact congrArg (!·) e
    · intro a b c d e f
      change (a.1 && c.1) = (b.1 && d.1)
      rw [e, f]

theorem tag_removal (Γ : Premises) (q : Formula) :
    entails tagged Γ q ↔ entails classicalAnd Γ q := by
  unfold tagged
  rw [pair_criterion]
  exact ⟨fun h => h.1 ⟨fun _ => false, fun _ _ => trivial⟩,
    fun h => ⟨fun _ => h, fun _ _ _ => trivial⟩⟩

/-- Change only negation. Negating now reads the tag when setting the first bit. -/
def inspected : Matrix (Bool × Bool) :=
  { tagged with unary := fun x => (!x.2, !x.1) }

/-- An agreement on designation that survives all tests in one algebra can
be defeated by a single occurrence of negation in another. -/
theorem visible_tag :
    leibniz tagged (true, false) (true, true) ∧
    inspected.designated (true, false) ∧ inspected.designated (true, true) ∧
    ¬ leibniz inspected (true, false) (true, true) := by
  refine ⟨(tag_kernel ..).mpr rfl, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, ?_⟩
  intro h
  exact Bool.false_ne_true ((h (.unary .hole)).mp ⟨rfl, trivial⟩).1

def two (p q : Formula) : Premises := fun f => f = p ∨ f = q

/-- Introduction works for both operations, hence for their pairing. -/
theorem paired_introduction (p q : Formula) :
    entails (pair classicalAnd classicalOr) (two p q) (combine p q) := by
  intro v hv
  have hp := hv p (.inl rfl)
  have hq := hv q (.inr rfl)
  change (eval _ v p).1 = true ∧ (eval _ v p).2 = true at hp
  change (eval _ v q).1 = true ∧ (eval _ v q).2 = true at hq
  change ((eval _ v p).1 && (eval _ v q).1) = true ∧
    ((eval _ v p).2 || (eval _ v q).2) = true
  rw [hp.1, hp.2, hq.1, hq.2]
  exact ⟨rfl, rfl⟩

/-- Pairing conjunction with disjunction loses left elimination even
though both components and the pair can satisfy the premise. -/
theorem projection_lost :
    let Γ := fun f => f = combine (atom 0) (atom 1)
    entails classicalAnd Γ (atom 0) ∧
    satisfiable (pair classicalAnd classicalOr) Γ ∧
    ¬ entails (pair classicalAnd classicalOr) Γ (atom 0) := by
  intro Γ
  let v : Nat → Bool × Bool := fun n => (true, n != 0)
  have witness : accepts (pair classicalAnd classicalOr) v Γ := by
    rintro _ rfl
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ⟨v, witness⟩, fun h => Bool.false_ne_true (h v witness).2⟩
  intro w hw
  have h : (w 0 && w 1) = true := hw _ rfl
  exact (Bool.and_eq_true_iff.mp h).1

/-- Here the second matrix has a countermodel. It cannot lift through
the product, because the first component cannot accept both premises. -/
theorem blocked_countermodel :
    let Γ := two (atom 0) (neg (atom 0))
    ¬ satisfiable classicalAnd Γ ∧
    satisfiable inspected Γ ∧ ¬ entails inspected Γ (atom 1) ∧
    entails (pair classicalAnd inspected) Γ (atom 1) := by
  intro Γ
  let v : Nat → Bool × Bool := fun n => (n == 0, false)
  have sat : accepts inspected v Γ := by
    rintro _ (rfl | rfl) <;> exact ⟨rfl, trivial⟩
  have impossible : ¬ satisfiable classicalAnd Γ := by
    rintro ⟨w, hw⟩
    have yes : w 0 = true := hw _ (.inl rfl)
    have no : (!w 0) = true := hw _ (.inr rfl)
    rw [yes] at no
    exact Bool.false_ne_true no
  exact ⟨impossible, ⟨v, sat⟩, fun h => Bool.false_ne_true (h v sat).1,
    (pair_criterion ..).mpr ⟨fun _ w h => (impossible ⟨w, h⟩).elim,
      fun h => (impossible h).elim⟩⟩

end Philosophy.Logic.Studies.Algebras
