module

public import Std

/-!
# Tarski — The undefinability of truth

Why can a truth predicate succeed for every sentence of a lower language and fail for the
language that contains it?
-/

@[expose] public section
namespace Philosophy.Arguments.Undefinability

namespace Reconstruction

/- First-order arithmetic with one numeral symbol for each natural number.
   At level 0 no extra predicate is permitted. At level n a unary predicate
   with index k < n is allowed. Variables are de Bruijn indices. -/

inductive Term where
  | var (i : Nat)
  | num (n : Nat)
  | plus (a b : Term)
  | times (a b : Term)

inductive Form where
  | equal (a b : Term)
  | pred (k : Nat) (a : Term)
  | neg (p : Form)
  | conj (p q : Form)
  | ex (p : Form)

open Term Form
abbrev Env := Nat → Nat
abbrev Library := Nat → Nat → Prop

def empty : Env := fun _ => 0
def push (x : Nat) (ρ : Env) : Env
  | 0 => x
  | i+1 => ρ i

def value (ρ : Env) : Term → Nat
  | var i => ρ i
  | num n => n
  | plus a b => value ρ a + value ρ b
  | times a b => value ρ a * value ρ b

def sat (lib : Library) (ρ : Env) : Form → Prop
  | equal a b => value ρ a = value ρ b
  | pred k a => lib k (value ρ a)
  | neg p => ¬ sat lib ρ p
  | conj p q => sat lib ρ p ∧ sat lib ρ q
  | ex p => ∃ x, sat lib (push x ρ) p

def Scope (depth : Nat) : Term → Prop
  | var i => i < depth
  | num _ => True
  | plus a b | times a b => Scope depth a ∧ Scope depth b

def Legal (n depth : Nat) : Form → Prop
  | equal a b => Scope depth a ∧ Scope depth b
  | pred k a => k < n ∧ Scope depth a
  | neg p => Legal n depth p
  | conj p q => Legal n depth p ∧ Legal n depth q
  | ex p => Legal n (depth + 1) p

variable {n d : Nat} {a : Term} {p : Form}

theorem value_agreement (h : Scope d a) {ρ σ : Env} (e : ∀ i, i < d → ρ i = σ i) :
    value ρ a = value σ a := by
  induction a with
  | var i => exact e i h
  | num => rfl
  | plus a b x y | times a b x y => simp only [value, x h.1, y h.2]

theorem agreement (h : Legal n d p) {ρ σ : Env} {r s : Library}
    (e : ∀ i, i < d → ρ i = σ i)
    (f : ∀ k, k < n → ∀ x, r k x ↔ s k x) :
    sat r ρ p ↔ sat s σ p := by
  induction p generalizing d ρ σ with
  | equal a b => simp only [sat, value_agreement h.1 e, value_agreement h.2 e]
  | pred k a => rw [sat, sat, value_agreement h.2 e]; exact f k h.1 _
  | neg p i => exact not_congr (i h e)
  | conj p q i j => exact and_congr (i h.1 e) (j h.2 e)
  | ex p i =>
    refine exists_congr fun x => i h ?_
    intro k hk
    cases k with
    | zero => rfl
    | succ k => exact e k (Nat.lt_of_succ_lt_succ hk)

theorem lift_level {m e : Nat} (h : Legal n d p) (levels : n ≤ m) (depths : d ≤ e) :
    Legal m e p := by
  have shift {a : Term} {i j : Nat} (scope : Scope i a) (hij : i ≤ j) :
      Scope j a := by
    induction a with
    | var => exact Nat.lt_of_lt_of_le scope hij
    | num => exact True.intro
    | plus _ _ l r | times _ _ l r => exact ⟨l scope.1, r scope.2⟩
  induction p generalizing d e with
  | equal => exact ⟨shift h.1 depths, shift h.2 depths⟩
  | pred => exact ⟨Nat.lt_of_lt_of_le h.1 levels, shift h.2 depths⟩
  | neg _ i => exact i h depths
  | conj _ _ i j => exact ⟨i h.1 depths, j h.2 depths⟩
  | ex _ i => exact i h (Nat.succ_le_succ depths)

/- A polynomial pairing, injective by disjoint square intervals. The
   codes need only name expressions. No global decoder is required. -/
def pair (x y : Nat) : Nat := (x + y) * (x + y) + x

theorem pair_strict {x y u v : Nat} (h : x + y < u + v) :
    pair x y < pair u v := by
  have bound := Nat.mul_le_mul (show x + y + 1 ≤ u + v from h)
    (show x + y + 1 ≤ u + v from h)
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at bound
  unfold pair
  omega

theorem pair_eq {x y u v : Nat} : pair x y = pair u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have e : x + y = u + v := by
      rcases Nat.lt_trichotomy (x+y) (u+v) with l | e | r
      · exact False.elim ((Nat.ne_of_lt (pair_strict l)) h)
      · exact e
      · exact False.elim ((Nat.ne_of_lt (pair_strict r)) h.symm)
    unfold pair at h
    rw [e] at h
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

def termCode : Term → Nat
  | var i => pair 0 i
  | num m => pair 1 m
  | plus x y => pair 2 (pair (termCode x) (termCode y))
  | times x y => pair 3 (pair (termCode x) (termCode y))

def code : Form → Nat
  | equal x y => pair 0 (pair (termCode x) (termCode y))
  | pred k x => pair 1 (pair k (termCode x))
  | neg q => pair 2 (code q)
  | conj q r => pair 3 (pair (code q) (code r))
  | ex q => pair 4 (code q)

theorem term_injective {x y : Term} (e : termCode x = termCode y) : x = y := by
  induction x generalizing y <;> cases y <;>
    simp only [termCode, pair_eq] at e <;> first | contradiction | grind

theorem injective {q : Form} (e : code p = code q) : p = q := by
  induction p generalizing q <;> cases q <;>
    simp only [code, pair_eq] at e <;> first | contradiction | grind [term_injective]

/- Closing a formula by existential equality, rather than traversing it
   to substitute a numeral. Its code is then a fixed polynomial. -/
def close (q : Form) (x : Nat) := ex (conj (equal (var 0) (num x)) q)

def join (x y : Term) : Term := plus (times (plus x y) (plus x y)) x

def diagonalTerm (y : Term) : Term :=
  join (num 4) (join (num 3)
    (join (join (num 0) (join (num (termCode (var 0))) (join (num 1) y))) y))

theorem eval_join (ρ : Env) (x y : Term) :
    value ρ (join x y) = pair (value ρ x) (value ρ y) := rfl

theorem eval_diagonal (ρ : Env) (y : Term) (q : Form) (e : value ρ y = code q) :
    value ρ (diagonalTerm y) = code (close q (code q)) := by
  simp only [diagonalTerm, eval_join, value, e, close, code, termCode]

theorem diagonal_scope {y : Term} (h : Scope d y) : Scope d (diagonalTerm y) := by
  have joinScope {x y : Term} (hx : Scope d x) (hy : Scope d y) :
      Scope d (join x y) := ⟨⟨⟨hx, hy⟩, hx, hy⟩, hx⟩
  exact joinScope True.intro (joinScope True.intro
    (joinScope (joinScope True.intro (joinScope True.intro (joinScope True.intro h))) h))

def template (q : Form) :=
  ex (conj (equal (var 0) (diagonalTerm (var 1))) q)

def fixedPoint (q : Form) := close (template q) (code (template q))

theorem well_formed (h : Legal n 1 p) : Legal n 0 (fixedPoint p) := by
  have t : Legal n 1 (template p) :=
    ⟨⟨Nat.zero_lt_succ _, diagonal_scope (Nat.lt_succ_self 1)⟩,
      lift_level h (Nat.le_refl n) (Nat.le_succ 1)⟩
  exact ⟨⟨Nat.zero_lt_succ _, True.intro⟩, t⟩

theorem closes (r : Library) (ρ : Env) (q : Form) (x : Nat) :
    sat r ρ (close q x) ↔ sat r (push x ρ) q := by
  constructor
  · rintro ⟨y, e, h⟩
    change y = x at e
    exact e ▸ h
  · exact fun h => ⟨x, rfl, h⟩

theorem diagonal (r : Library) (ρ : Env) (h : Legal n 1 p) :
    sat r ρ (fixedPoint p) ↔ sat r (push (code (fixedPoint p)) ρ) p := by
  let σ := push (code (template p)) ρ
  have computes (x : Nat) :
      value (push x σ) (diagonalTerm (var 1)) = code (fixedPoint p) :=
    eval_diagonal _ _ (template p) rfl
  have tail (x : Nat) : sat r (push x σ) p ↔ sat r (push x ρ) p := by
    apply agreement h _ (fun _ _ _ => Iff.rfl)
    intro i hi
    have : i = 0 := by omega
    subst i
    rfl
  rw [fixedPoint, closes]
  constructor
  · rintro ⟨x, e, hp⟩
    have eq : x = code (fixedPoint p) := Eq.trans e (computes x)
    exact eq ▸ (tail x).mp hp
  · exact fun hp => ⟨_, (computes _).symm, (tail _).mpr hp⟩

def Correct (r : Library) (n : Nat) (test : Form) :=
  ∀ q, Legal n 0 q → (sat r (push (code q) empty) test ↔ sat r empty q)

theorem undefinable (r : Library) (h : Legal n 1 p) : ¬ Correct r n p := by
  intro adequate
  have hneg : Legal n 1 (neg p) := h
  have liar := diagonal r empty hneg
  have claims := adequate _ (well_formed hneg)
  exact iff_not_self (liar.trans (not_congr claims))

/-- Each new level interprets one fresh predicate, using the satisfaction
    relation already constructed for the preceding language. -/
def levels : Nat → Library
  | 0 => fun _ _ => False
  | n+1 => fun k x =>
      if k = n then ∃ q, Legal n 0 q ∧ code q = x ∧ sat (levels n) empty q
      else levels n k x

theorem retains (h : Legal n d p) (ρ : Env) :
    sat (levels n) ρ p ↔ sat (levels (n+1)) ρ p := by
  apply agreement h (fun _ _ => rfl)
  intro k hk x
  simp only [levels, ite_eq_right (Nat.ne_of_lt hk)]

def truthAt (n : Nat) : Form := pred n (var 0)

theorem hierarchy (n : Nat) :
    Legal (n+1) 1 (truthAt n) ∧ Correct (levels (n+1)) n (truthAt n) ∧
    ¬ Correct (levels (n+1)) (n+1) (truthAt n) := by
  have ok : Legal (n+1) 1 (truthAt n) := ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
  refine ⟨ok, ?_, undefinable _ ok⟩
  intro q legal
  rw [← retains legal]
  change levels (n+1) n (code q) ↔ _
  simp only [levels, ↓reduceIte]
  constructor
  · rintro ⟨s, _, e, holds⟩
    exact injective e ▸ holds
  · exact fun trueQ => ⟨q, legal, rfl, trueQ⟩

/- The union of the stages interprets every lower predicate at once. -/
def unionModel : Library := fun k => levels (k+1) k

theorem stable {k : Nat} (hk : k < n) (x : Nat) :
    levels n k x ↔ unionModel k x := by
  induction n with
  | zero => omega
  | succ n i =>
    by_cases eq : k = n
    · subst n
      exact Iff.rfl
    · simp only [levels, ite_eq_right eq]
      exact i (by omega)

theorem same_meaning (h : Legal n d p) (ρ : Env) :
    sat (levels n) ρ p ↔ sat unionModel ρ p :=
  agreement h (fun _ _ => rfl) (fun _ hk => stable hk)

theorem union_correct (n : Nat) : Correct unionModel n (truthAt n) := by
  intro q legal
  have valid := hierarchy n
  exact (same_meaning valid.1 _).symm.trans
    ((valid.2.1 q legal).trans (same_meaning (lift_level legal (Nat.le_succ n) (Nat.le_refl _)) _))

def liar (n : Nat) := fixedPoint (neg (truthAt n))

/-- The liar concerning level n is outside that predicate's domain.
    The chosen convention makes predicates false outside their domain. -/
theorem new_sentence (n : Nat) :
    Legal (n+1) 0 (liar n) ∧ ¬ Legal n 0 (liar n) ∧
    sat unionModel empty (liar n) ∧
    ¬ unionModel n (code (liar n)) ∧ unionModel (n+1) (code (liar n)) := by
  have ok : Legal (n+1) 1 (neg (truthAt n)) := (hierarchy n).1
  have next : Legal (n+1) 0 (liar n) := well_formed ok
  have diag : sat unionModel empty (liar n) ↔ ¬ unionModel n (code (liar n)) :=
    diagonal unionModel empty ok
  have outside : ¬ Legal n 0 (liar n) := by
    intro h
    have truth : unionModel n (code (liar n)) ↔ sat unionModel empty (liar n) :=
      union_correct n _ h
    exact iff_not_self (diag.trans (not_congr truth))
  have no : ¬ unionModel n (code (liar n)) := by
    unfold unionModel
    simp only [levels, ↓reduceIte]
    rintro ⟨p, legal, e, _⟩
    exact outside (injective e ▸ legal)
  have yes := diag.mpr no
  exact ⟨next, outside, yes, no, (union_correct (n+1) _ next).mpr yes⟩

theorem no_uniform_truth (h : Legal n 1 p) :
    ¬ ∀ q, (∃ k, Legal k 0 q) →
        (sat unionModel (push (code q) empty) p ↔ sat unionModel empty q) :=
  fun all => undefinable unionModel h (fun q legal => all q ⟨n, legal⟩)

def arithmeticFact := equal (plus (num 2) (num 2)) (num 4)

theorem arithmetic_example :
    unionModel 0 (code arithmeticFact) ∧ ¬ unionModel 0 (code (neg arithmeticFact)) := by
  have legal : Legal 0 0 arithmeticFact := ⟨⟨True.intro, True.intro⟩, True.intro⟩
  have fact : sat unionModel empty arithmeticFact := rfl
  exact ⟨(union_correct 0 _ legal).mpr fact, fun h =>
    (union_correct 0 (neg arithmeticFact) legal).mp h fact⟩

end Reconstruction

end Philosophy.Arguments.Undefinability
end
