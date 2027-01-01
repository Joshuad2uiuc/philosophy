module

public import Std

/-!
# Hume — The is–ought gap

Can the fact that an agent cannot perform an action settle whether the agent has a duty to
perform it?
-/

@[expose] public section
namespace Philosophy.Arguments.IsOught

/-!
Hume's is–ought problem, following Russell (2022).
Theorems about pairs of models, then the entire deontic-modal language.
Additional consequences and negative controls are marked separately.
-/
namespace Reconstruction

/- Russell §4. A proposition over models may denote one sentence or the
   joint satisfaction of an arbitrary premise set. -/
namespace Barrier
universe u
variable {U : Type u} {R : U → U → Prop} {G C : U → Prop}

def Entails (G C : U → Prop) : Prop := ∀ m, G m → C m
def Breakable (R : U → U → Prop) (C : U → Prop) : Prop :=
  ∃ m n, C m ∧ R m n ∧ ¬ C n
def Preserved (R : U → U → Prop) (G : U → Prop) : Prop := ¬ Breakable R G
def Exception (R : U → U → Prop) (G C : U → Prop) : Prop :=
  ∀ m n, G m → R m n → C n
def Fragile (R : U → U → Prop) (C : U → Prop) : Prop :=
  ∀ m, C m → ∃ n, R m n ∧ ¬ C n

theorem preserved_iff : Preserved R G ↔ ∀ m n, G m → R m n → G n := by
  constructor
  · intro h m n hm r
    exact Classical.byContradiction fun hn => h ⟨m, n, hm, r, hn⟩
  · intro h
    rintro ⟨m, n, hm, r, hn⟩
    exact hn (h m n hm r)

-- This is the proof step which produces the countermodel.
theorem move_countermodel (h : Preserved R G) (m n : U)
    (hm : G m) (r : R m n) (hn : ¬ C n) : G n ∧ ¬ C n :=
  ⟨preserved_iff.mp h m n hm r, hn⟩

theorem must_meet_exception (h : Preserved R G) (e : Entails G C) :
    Exception R G C :=
  fun m n hm r => e n (preserved_iff.mp h m n hm r)

-- Theorem 2, in the form used in the published proof.
-- The named classification of C is logically dispensable.
theorem limited_general (h : Preserved R G) (_hc : Breakable R C)
    (noException : ¬ Exception R G C) : ¬ Entails G C :=
  fun e => noException (must_meet_exception h e)

-- Proposition 1. Negation is interpreted pointwise.
theorem breakable_neg (symm : ∀ m n, R m n → R n m) (h : Breakable R C) :
    Breakable R (fun m => ¬ C m) := by
  obtain ⟨m, n, hm, r, hn⟩ := h
  exact ⟨n, m, hn, symm m n r, fun h' => h' hm⟩

-- Additional checks on the hypotheses and the scope of the result.
theorem exception_iff (refl : ∀ m, R m m) (h : Preserved R G) :
    Exception R G C ↔ Entails G C :=
  ⟨fun e m hm => e m m hm (refl m), must_meet_exception h⟩

theorem fragile_barrier (sat : ∃ m, G m) (h : Preserved R G)
    (f : Fragile R C) : ¬ Entails G C := by
  obtain ⟨m, hm⟩ := sat
  intro e
  obtain ⟨n, r, hn⟩ := f m (e m hm)
  exact hn (must_meet_exception h e m n hm r)

-- A directed edge loses both reflexivity and symmetry. These two
-- failures separate the reverse implication and the negation rule.
def edge (m n : Bool) : Prop := m = false ∧ n = true

theorem directed_exception :
    Preserved edge (fun _ => True) ∧
    Exception edge (fun _ => True) (fun b => b = true) ∧
    ¬ Entails (fun _ => True) (fun b => b = true) := by
  refine ⟨preserved_iff.mpr (fun _ _ _ _ => True.intro), fun _ _ _ h => h.2, ?_⟩
  intro e
  exact Bool.noConfusion (e false True.intro)

theorem directed_neg :
    Breakable edge (fun b => b = false) ∧
    ¬ Breakable edge (fun b => ¬ b = false) := by
  refine ⟨⟨false, true, rfl, ⟨rfl, rfl⟩, by decide⟩, ?_⟩
  rintro ⟨_, _, hn, r, _⟩
  exact hn r.1
end Barrier

/- Russell §4.1.8, pp. 624–626. W may be any nonempty small type.
   The actual world supplies a witness. A standard is any inhabited
   subset of W. The same interpretation is used at every standard. -/
namespace DML
open Barrier

inductive Fml (A : Type) where
  | atom : A → Fml A
  | neg : Fml A → Fml A
  | conj : Fml A → Fml A → Fml A
  | disj : Fml A → Fml A → Fml A
  | imp : Fml A → Fml A → Fml A
  | box : Fml A → Fml A
  | dia : Fml A → Fml A
  | obl : Fml A → Fml A
  | perm : Fml A → Fml A

structure Base (A : Type) where
  W : Type
  actual : W
  I : A → W → Prop

structure Standard (W : Type) where
  S : W → Prop
  inhabited : ∃ w, S w

structure Model (A : Type) where
  base : Base A
  std : Standard base.W

variable {A W : Type}
open Fml

def eval (I : A → W → Prop) (T : Standard W) : Fml A → W → Prop
  | atom a, w => I a w
  | neg p, w => ¬ eval I T p w
  | conj p q, w => eval I T p w ∧ eval I T q w
  | disj p q, w => eval I T p w ∨ eval I T q w
  | imp p q, w => eval I T p w → eval I T q w
  | box p, _ => ∀ w, eval I T p w
  | dia p, _ => ∃ w, eval I T p w
  | obl p, _ => ∀ w, T.S w → eval I T p w
  | perm p, _ => ∃ w, T.S w ∧ eval I T p w

def Holds (p : Fml A) (m : Model A) : Prop :=
  eval m.base.I m.std p m.base.actual

-- A structure equality fixes W, the actual world and the interpretation.
-- The potentially different standards are outside this equality.
def Shift (m n : Model A) : Prop := m.base = n.base
def Normative (p : Fml A) : Prop := Breakable Shift (Holds p)
def Descriptive (p : Fml A) : Prop := Preserved Shift (Holds p)
def Valid (p : Fml A) : Prop := ∀ m, Holds p m
def Synthetic (p : Fml A) : Prop := (∃ m, Holds p m) ∧ ¬ Valid p

abbrev Theory (A : Type) := Fml A → Prop
def Models (Γ : Theory A) (m : Model A) : Prop := ∀ p, Γ p → Holds p m
def Consequence (Γ : Theory A) (p : Fml A) : Prop := Entails (Models Γ) (Holds p)
def NonNormative (Γ : Theory A) : Prop := Preserved Shift (Models Γ)
def Unless (Γ : Theory A) (p : Fml A) : Prop := Exception Shift (Models Γ) (Holds p)

theorem limited_normative {Γ : Theory A} {p : Fml A}
    (h : NonNormative Γ) (hn : Normative p) (hu : ¬ Unless Γ p) :
    ¬ Consequence Γ p :=
  limited_general h hn hu

theorem unless_iff {Γ : Theory A} {p : Fml A} (h : NonNormative Γ) :
    Unless Γ p ↔ Consequence Γ p :=
  exception_iff (fun _ => rfl) h

theorem normative_neg {p : Fml A} (h : Normative p) : Normative (neg p) :=
  breakable_neg (fun _ _ h => Eq.symm h) h

theorem valid_descriptive {p : Fml A} (h : Valid p) : Descriptive p :=
  preserved_iff.mpr fun _ n _ _ => h n

theorem members_preserved {Γ : Theory A}
    (h : ∀ p, Γ p → Descriptive p) : NonNormative Γ :=
  preserved_iff.mpr fun m n hm r p hp => preserved_iff.mp (h p hp) m n (hm p hp) r

theorem preserve_one {p : Fml A} (h : Descriptive p)
    (I : A → W → Prop) (S T : Standard W) (w : W) :
    eval I S p w → eval I T p w :=
  fun hp => preserved_iff.mp h ⟨⟨W,w,I⟩,S⟩ ⟨⟨W,w,I⟩,T⟩ hp rfl

-- A pointwise, world-by-world characterization. The designated world
-- can be set to any w because the evaluation clauses never consult it.
theorem descriptive_iff {p : Fml A} :
    Descriptive p ↔ ∀ (V : Type) (I : A → V → Prop) (S T : Standard V) (w : V),
      eval I S p w ↔ eval I T p w := by
  constructor
  · intro h V I S T w
    exact ⟨preserve_one h I S T w, preserve_one h I T S w⟩
  · intro h
    apply preserved_iff.mpr
    rintro ⟨b,S⟩ ⟨b',T⟩ hp r
    change b = b' at r
    subst b'
    exact (h b.W b.I S T b.actual).mp hp

/- All eight deontic-modal principles from §2.1, including Prop. 3. -/
theorem dm1 (p : Fml A) : Entails (Holds (obl p)) (Holds (dia p)) := by
  intro m h
  obtain ⟨w, hw⟩ := m.std.inhabited
  exact ⟨w, h w hw⟩

theorem dm2 (p : Fml A) : Entails (Holds (neg (dia p))) (Holds (neg (obl p))) :=
  fun m h ho => h (dm1 p m ho)

theorem dm3 (p : Fml A) : Entails (Holds (box p)) (Holds (perm p)) := by
  intro m h
  obtain ⟨w, hw⟩ := m.std.inhabited
  exact ⟨w, hw, h w⟩

theorem dm4 (p : Fml A) : Entails (Holds (neg (perm p))) (Holds (neg (box p))) :=
  fun m h hb => h (dm3 p m hb)

theorem dm5 (p : Fml A) : Entails (Holds (perm p)) (Holds (dia p)) := by
  rintro m ⟨w, _, hw⟩
  exact ⟨w, hw⟩

theorem dm6 (p : Fml A) : Entails (Holds (neg (dia p))) (Holds (neg (perm p))) :=
  fun m h hp => h (dm5 p m hp)

theorem dm7 (p : Fml A) : Entails (Holds (box p)) (Holds (obl p)) :=
  fun _ h w _ => h w

theorem dm8 (p : Fml A) : Entails (Holds (neg (obl p))) (Holds (neg (box p))) :=
  fun m h hb => h (dm7 p m hb)

-- If the nonemptiness clause is removed, a one-point domain with an
-- empty standard violates both DM1 (p false) and DM3 (p true).
theorem empty_standard :
    ∃ S : Unit → Prop, (¬ ∃ w, S w) ∧
      ((∀ w, S w → False) ∧ ¬ ∃ _w : Unit, False) ∧
      ((∀ _w : Unit, True) ∧ ¬ ∃ w, S w ∧ True) := by
  exact ⟨fun _ => False, fun ⟨_,h⟩ => h,
    ⟨fun _ h => h, fun ⟨_,h⟩ => h⟩, ⟨fun _ => True.intro, fun ⟨_,h,_⟩ => h⟩⟩

/- Semantic classification. A Flat matrix uses only truth functions.
   ModalOnly also permits box and diamond, with arbitrary nesting. -/
def Flat : Fml A → Prop
  | atom _ => True
  | neg p => Flat p
  | conj p q | disj p q | imp p q => Flat p ∧ Flat q
  | box _ | dia _ | obl _ | perm _ => False

def ModalOnly : Fml A → Prop
  | atom _ => True
  | neg p | box p | dia p => ModalOnly p
  | conj p q | disj p q | imp p q => ModalOnly p ∧ ModalOnly q
  | obl _ | perm _ => False

theorem modal_descriptive {p : Fml A} (hp : ModalOnly p) : Descriptive p := by
  apply descriptive_iff.mpr
  intro V I S T w
  induction p generalizing w with
  | atom _ => exact Iff.rfl
  | neg p ih => exact not_congr (ih hp w)
  | conj p q ih jh => exact and_congr (ih hp.1 w) (jh hp.2 w)
  | disj p q ih jh => exact or_congr (ih hp.1 w) (jh hp.2 w)
  | imp p q ih jh => exact imp_congr (ih hp.1 w) (jh hp.2 w)
  | box p ih => exact forall_congr' (ih hp)
  | dia p ih => exact exists_congr (ih hp)
  | obl | perm => exact False.elim hp

theorem flat_agreement {V : Type} (p : Fml A) (I : A → W → Prop)
    (J : A → V → Prop) (S : Standard W) (T : Standard V) (w : W) (v : V)
    (same : ∀ a, I a w ↔ J a v) (hp : Flat p) :
    eval I S p w ↔ eval J T p v := by
  induction p with
  | atom a => exact same a
  | neg p ih => exact not_congr (ih hp)
  | conj p q ih jh => exact and_congr (ih hp.1) (jh hp.2)
  | disj p q ih jh => exact or_congr (ih hp.1) (jh hp.2)
  | imp p q ih jh => exact imp_congr (ih hp.1) (jh hp.2)
  | box | dia | obl | perm => exact False.elim hp

theorem flat_descriptive {p : Fml A} (hp : Flat p) : Descriptive p :=
  descriptive_iff.mpr fun _ I S T w =>
    flat_agreement p I I S T w w (fun _ => Iff.rfl) hp

def only (w : W) : Standard W := ⟨fun v => v = w, ⟨w,rfl⟩⟩
def allWorlds (w : W) : Standard W := ⟨fun _ => True, ⟨w,True.intro⟩⟩

-- Additional result. S-shift invariance is exactly equivalence to
-- the modal formula obtained by replacing O and P by box and diamond.
def erase : Fml A → Fml A
  | atom a => atom a
  | neg p => neg (erase p)
  | conj p q => conj (erase p) (erase q)
  | disj p q => disj (erase p) (erase q)
  | imp p q => imp (erase p) (erase q)
  | box p | obl p => box (erase p)
  | dia p | perm p => dia (erase p)

theorem erase_modal (p : Fml A) : ModalOnly (erase p) := by
  induction p with
  | atom => exact True.intro
  | neg p ih | box p ih | dia p ih | obl p ih | perm p ih => exact ih
  | imp p q ih jh | disj p q ih jh | conj p q ih jh => exact ⟨ih,jh⟩

theorem erase_semantics (I : A → W → Prop) (S : Standard W) (w₀ : W)
    (p : Fml A) (w : W) :
    eval I S (erase p) w ↔ eval I (allWorlds w₀) p w := by
  induction p generalizing w with
  | atom => exact Iff.rfl
  | neg p ih => exact not_congr (ih w)
  | conj p q ih jh => exact and_congr (ih w) (jh w)
  | disj p q ih jh => exact or_congr (ih w) (jh w)
  | imp p q ih jh => exact imp_congr (ih w) (jh w)
  | box p ih => exact forall_congr' ih
  | dia p ih => exact exists_congr ih
  | obl p ih =>
    exact ⟨fun h v _ => (ih v).mp (h v), fun h v => (ih v).mpr (h v True.intro)⟩
  | perm p ih =>
    refine ⟨?_, ?_⟩
    · rintro ⟨v,h⟩
      exact ⟨v, True.intro, (ih v).mp h⟩
    · rintro ⟨v,_,h⟩
      exact ⟨v,(ih v).mpr h⟩

def Equivalent (p q : Fml A) : Prop := ∀ m, Holds p m ↔ Holds q m

theorem descriptive_erase_iff (p : Fml A) : Descriptive p ↔ Equivalent p (erase p) := by
  constructor
  · intro h m
    exact (descriptive_iff.mp h _ m.base.I m.std (allWorlds m.base.actual)
      m.base.actual).trans (erase_semantics m.base.I m.std m.base.actual p m.base.actual).symm
  · intro e
    apply preserved_iff.mpr
    intro m n h r
    exact (e n).mpr (preserved_iff.mp (modal_descriptive (erase_modal p))
      m n ((e m).mp h) r)

/- A two-world construction for arbitrary actual truth assignments. -/
def join (b c : Base A) : Base A :=
  ⟨Bool, false, fun a x => if x then c.I a c.actual else b.I a b.actual⟩

theorem join_left {p : Fml A} (hp : Flat p) (m n : Model A) (S : Standard Bool) :
    Holds p ⟨join m.base n.base,S⟩ ↔ Holds p m :=
  flat_agreement p (join m.base n.base).I m.base.I S m.std false m.base.actual
    (fun _ => Iff.rfl) hp

theorem join_right {p : Fml A} (hp : Flat p) (m n : Model A) (S : Standard Bool) :
    eval (join m.base n.base).I S p true ↔ Holds p n :=
  flat_agreement p (join m.base n.base).I n.base.I S n.std true n.base.actual
    (fun _ => Iff.rfl) hp

theorem singleton_obl (b : Base A) (p : Fml A) (w : b.W) :
    Holds (obl p) ⟨b,only w⟩ ↔ eval b.I (only w) p w := by
  refine ⟨fun h => h w rfl, ?_⟩
  intro h v hv
  change v = w at hv
  subst v
  exact h

theorem singleton_perm (b : Base A) (p : Fml A) (w : b.W) :
    Holds (perm p) ⟨b,only w⟩ ↔ eval b.I (only w) p w := by
  refine ⟨?_, fun h => ⟨w,rfl,h⟩⟩
  rintro ⟨v,hv,h⟩
  change v = w at hv
  subst v
  exact h

theorem countermodel {p : Fml A} (h : ¬ Valid p) : ∃ n, ¬ Holds p n := by
  apply Classical.byContradiction
  intro block
  exact h fun n => Classical.byContradiction fun hn => block ⟨n,hn⟩

-- Russell p. 625, remark on synthetic truth-functional matrices.
theorem synthetic_normative {p : Fml A} (hp : Flat p) (hs : Synthetic p) :
    Normative (obl p) ∧ Normative (perm p) := by
  obtain ⟨⟨m,hm⟩,h⟩ := hs
  obtain ⟨n,hn⟩ := countermodel h
  let b := join m.base n.base
  have l : eval b.I (only false) p false := (join_left hp m n (only false)).mpr hm
  have r : ¬ eval b.I (only true) p true :=
    fun h => hn ((join_right hp m n (only true)).mp h)
  exact ⟨⟨⟨b,only false⟩, ⟨b,only true⟩, (singleton_obl b p false).mpr l, rfl,
      fun h => r ((singleton_obl b p true).mp h)⟩,
    ⟨⟨b,only false⟩, ⟨b,only true⟩, (singleton_perm b p false).mpr l, rfl,
      fun h => r ((singleton_perm b p true).mp h)⟩⟩

-- Converse, valid for the inner matrix even with nested operators.
theorem normative_synthetic {p : Fml A} (h : Normative (obl p) ∨ Normative (perm p)) :
    Synthetic p := by
  rcases h with ⟨m,n,hm,_,hn⟩ | ⟨m,n,hm,_,hn⟩
  · obtain ⟨w,hw⟩ := m.std.inhabited
    refine ⟨⟨⟨⟨m.base.W,w,m.base.I⟩,m.std⟩,hm w hw⟩, ?_⟩
    exact fun h => hn fun v _ => h ⟨⟨n.base.W,v,n.base.I⟩,n.std⟩
  · obtain ⟨w,_,hw⟩ := hm
    obtain ⟨v,hv⟩ := n.std.inhabited
    refine ⟨⟨⟨⟨m.base.W,w,m.base.I⟩,m.std⟩,hw⟩, ?_⟩
    exact fun h => hn ⟨v,hv,h ⟨⟨n.base.W,v,n.base.I⟩,n.std⟩⟩

theorem flat_classification {p : Fml A} (hp : Flat p) :
    (Normative (obl p) ↔ Synthetic p) ∧ (Normative (perm p) ↔ Synthetic p) :=
  ⟨⟨fun h => normative_synthetic (Or.inl h), fun s => (synthetic_normative hp s).1⟩,
   ⟨fun h => normative_synthetic (Or.inr h), fun s => (synthetic_normative hp s).2⟩⟩

/- Two additional tests that give a criterion independent of Unless.
   They use all nonempty standards, particularly the singleton {w}. -/
theorem permission_iff_necessity {Γ : Theory A} {p : Fml A}
    (hΓ : NonNormative Γ) (hp : Descriptive p) :
    Consequence Γ (perm p) ↔ Consequence Γ (box p) := by
  constructor
  · intro h m hg w
    have hs := preserved_iff.mp hΓ m ⟨m.base,only w⟩ hg rfl
    have hw := (singleton_perm m.base p w).mp (h _ hs)
    exact preserve_one hp m.base.I (only w) m.std w hw
  · exact fun h m hg => dm3 p m (h m hg)

theorem obligation_iff_necessity {Γ : Theory A} {p : Fml A}
    (hΓ : NonNormative Γ) (hp : Descriptive p) :
    Consequence Γ (obl p) ↔ Consequence Γ (box p) := by
  constructor
  · intro h m hg w
    have hs := preserved_iff.mp hΓ m ⟨m.base,only w⟩ hg rfl
    have hw := (singleton_obl m.base p w).mp (h _ hs)
    exact preserve_one hp m.base.I (only w) m.std w hw
  · exact fun h m hg => dm7 p m (h m hg)

theorem no_obligation_iff_impossible {Γ : Theory A} {p : Fml A}
    (hΓ : NonNormative Γ) (hp : Descriptive p) :
    Consequence Γ (neg (obl p)) ↔ Consequence Γ (neg (dia p)) := by
  constructor
  · intro h m hg
    rintro ⟨w,hw⟩
    have hs := preserved_iff.mp hΓ m ⟨m.base,only w⟩ hg rfl
    exact h _ hs ((singleton_obl m.base p w).mpr
      (preserve_one hp m.base.I m.std (only w) w hw))
  · exact fun h m hg => dm2 p m (h m hg)

theorem no_permission_iff_impossible {Γ : Theory A} {p : Fml A}
    (hΓ : NonNormative Γ) (hp : Descriptive p) :
    Consequence Γ (neg (perm p)) ↔ Consequence Γ (neg (dia p)) := by
  constructor
  · intro h m hg
    rintro ⟨w,hw⟩
    have hs := preserved_iff.mp hΓ m ⟨m.base,only w⟩ hg rfl
    exact h _ hs ((singleton_perm m.base p w).mpr
      (preserve_one hp m.base.I m.std (only w) w hw))
  · exact fun h m hg => dm6 p m (h m hg)

-- For actual, truth-functional facts the barrier is stronger still.
-- One and the same explicit two-world model defeats both conclusions.
theorem flat_countermodel {Γ : Theory A} {p : Fml A}
    (f : ∀ q, Γ q → Flat q) (sat : ∃ m, Models Γ m)
    (hp : Flat p) (nonvalid : ¬ Valid p) :
    ∃ b : Base A, ∃ w : b.W, Models Γ ⟨b,only w⟩ ∧
      ¬ Holds (obl p) ⟨b,only w⟩ ∧ ¬ Holds (perm p) ⟨b,only w⟩ := by
  obtain ⟨m,hm⟩ := sat
  obtain ⟨n,hn⟩ := countermodel nonvalid
  let b := join m.base n.base
  have h : ¬ eval b.I (only true) p true :=
    fun hv => hn ((join_right hp m n (only true)).mp hv)
  refine ⟨b,true,?_, fun ho => h ((singleton_obl b p true).mp ho),
    fun hq => h ((singleton_perm b p true).mp hq)⟩
  exact fun q gq => (join_left (f q gq) m n (only true)).mpr (hm q gq)

theorem flat_iff_valid {Γ : Theory A} {p : Fml A}
    (f : ∀ q, Γ q → Flat q) (sat : ∃ m, Models Γ m) (hp : Flat p) :
    (Consequence Γ (obl p) ↔ Valid p) ∧
    (Consequence Γ (perm p) ↔ Valid p) := by
  have necessity : Valid p → Consequence Γ (box p) :=
    fun h m _ w => h ⟨⟨m.base.W,w,m.base.I⟩,m.std⟩
  have forward : Consequence Γ (obl p) ∨ Consequence Γ (perm p) → Valid p := by
    intro ent
    apply Classical.byContradiction
    intro hv
    obtain ⟨b,w,hm,hn,hn'⟩ := flat_countermodel f sat hp hv
    exact ent.elim (fun e => hn (e _ hm)) (fun e => hn' (e _ hm))
  exact ⟨⟨fun h => forward (Or.inl h), fun h m hg => dm7 p m (necessity h m hg)⟩,
         ⟨fun h => forward (Or.inr h), fun h m hg => dm3 p m (necessity h m hg)⟩⟩

/- Russell §§5.1–5.5. All entailments range over every DML model.
   Concrete models exhibit the classification of sentences and sets. -/
def single (p : Fml A) : Theory A := fun x => x = p
def pair (p q : Fml A) : Theory A := fun x => x = p ∨ x = q

theorem models_single {p : Fml A} {m : Model A} :
    Models (single p) m ↔ Holds p m := by
  refine ⟨fun h => h p rfl, ?_⟩
  rintro h _ rfl
  exact h

theorem models_pair {p q : Fml A} {m : Model A} :
    Models (pair p q) m ↔ Holds p m ∧ Holds q m := by
  refine ⟨fun h => ⟨h p (Or.inl rfl),h q (Or.inr rfl)⟩, ?_⟩
  rintro ⟨hp,hq⟩ _ (rfl|rfl)
  · exact hp
  · exact hq

theorem single_preserved {p : Fml A} (h : Descriptive p) :
    NonNormative (single p) := by
  apply members_preserved
  rintro _ rfl
  exact h

theorem single_entails {p q : Fml A} (h : Entails (Holds p) (Holds q)) :
    Consequence (single p) q := fun m hm => h m (models_single.mp hm)

-- §5.1. The three proposed conclusions are logical truths.
theorem logical_truths (p : Fml A) :
    Valid (disj (obl p) (neg (obl p))) ∧
    Valid (imp (obl p) (perm p)) ∧
    Valid (disj (perm p) (perm (neg p))) := by
  refine ⟨fun m => Classical.em (Holds (obl p) m), ?_, ?_⟩
  · intro m h
    obtain ⟨w,hw⟩ := m.std.inhabited
    exact ⟨w,hw,h w hw⟩
  · intro m
    obtain ⟨w,hw⟩ := m.std.inhabited
    rcases Classical.em (eval m.base.I m.std p w) with h|h
    · exact Or.inl ⟨w,hw,h⟩
    · exact Or.inr ⟨w,hw,h⟩

theorem logical_truths_descriptive (p : Fml A) :
    Descriptive (disj (obl p) (neg (obl p))) ∧
    Descriptive (imp (obl p) (perm p)) ∧
    Descriptive (disj (perm p) (perm (neg p))) := by
  obtain ⟨a,b,c⟩ := logical_truths p
  exact ⟨valid_descriptive a, valid_descriptive b, valid_descriptive c⟩

-- §5.2. Unsatisfiable premises vacuously meet the exception.
theorem contradiction (p q : Fml A) :
    NonNormative (pair p (neg p)) ∧
    Consequence (pair p (neg p)) (obl q) ∧ Unless (pair p (neg p)) (obl q) := by
  have no : ∀ m, Models (pair p (neg p)) m → False := by
    intro m hm
    obtain ⟨a,b⟩ := models_pair.mp hm
    exact b a
  exact ⟨preserved_iff.mpr (fun m _ h _ => (no m h).elim),
      fun m h => (no m h).elim, fun m _ h _ => (no m h).elim⟩

-- Two propositional letters and a frame with actual world false.
-- p has the constant value k. q holds exactly in world true.
def p : Fml Bool := atom false
def q : Fml Bool := atom true
def pq (k : Bool) : Base Bool :=
  ⟨Bool,false,fun a w => if a then w = true else k = true⟩
def mixed : Fml Bool := disj p (obl q)

theorem q_synthetic : Synthetic q := by
  let b : Base Bool := ⟨Bool,true,(pq false).I⟩
  exact ⟨⟨⟨b,only true⟩,rfl⟩, fun h => Bool.noConfusion (h ⟨pq false,only true⟩)⟩

theorem oq_normative : Normative (obl q) :=
  (synthetic_normative (p := q) True.intro q_synthetic).1

theorem mixed_normative : Normative mixed := by
  refine ⟨⟨pq false,only true⟩,⟨pq false,only false⟩,?_,rfl,?_⟩
  · exact Or.inr ((singleton_obl _ _ _).mpr rfl)
  · rintro (h|h)
    · exact Bool.noConfusion h
    · exact Bool.noConfusion (h false rfl)

-- §5.3 and §6. The exception holds despite global breakability.
-- Fragility would require failure at a shift of every satisfying model.
theorem prior_first :
    NonNormative (single p) ∧ Normative mixed ∧
    Consequence (single p) mixed ∧ Unless (single p) mixed ∧
    ¬ Fragile Shift (Holds mixed) := by
  have non : NonNormative (single p) := single_preserved (modal_descriptive True.intro)
  have e : Consequence (single p) mixed := fun _ h => Or.inl (models_single.mp h)
  have u : Unless (single p) mixed := must_meet_exception non e
  refine ⟨non,mixed_normative,e,u,?_⟩
  intro f
  let m : Model Bool := ⟨pq true,only true⟩
  have h : Models (single p) m := models_single.mpr rfl
  obtain ⟨n,r,hn⟩ := f m (e m h)
  exact hn (u m n h r)

theorem prior_conditional :
    Equivalent mixed (imp (neg p) (obl q)) ∧
    Normative (imp (neg p) (obl q)) ∧
    Unless (single p) (imp (neg p) (obl q)) := by
  have e : Equivalent mixed (imp (neg p) (obl q)) := by
    intro m
    constructor
    · exact fun h hn => Or.resolve_left h hn
    · intro h
      exact (Classical.em (Holds p m)).elim Or.inl (fun hn => Or.inr (h hn))
  obtain ⟨m,n,hm,r,hn⟩ := mixed_normative
  exact ⟨e, ⟨m,n,(e m).mp hm,r,fun h => hn ((e n).mpr h)⟩,
    fun a b ha hs => (e b).mp (prior_first.2.2.2.1 a b ha hs)⟩

-- §5.4. The set itself changes under the very same shift.
theorem prior_second :
    Breakable Shift (Models (pair mixed (neg p))) ∧ Normative (obl q) ∧
    Consequence (pair mixed (neg p)) (obl q) ∧
    ¬ Unless (pair mixed (neg p)) (obl q) := by
  let m : Model Bool := ⟨pq false,only true⟩
  let n : Model Bool := ⟨pq false,only false⟩
  have hm : Models (pair mixed (neg p)) m :=
    models_pair.mpr ⟨Or.inr ((singleton_obl _ _ _).mpr rfl), fun h => Bool.noConfusion h⟩
  have nfail : ¬ Holds (obl q) n := fun h => Bool.noConfusion (h false rfl)
  have e : Consequence (pair mixed (neg p)) (obl q) := by
    intro u hu
    obtain ⟨hmix,hp⟩ := models_pair.mp hu
    exact Or.resolve_left hmix hp
  exact ⟨⟨m,n,hm,rfl,fun h => nfail (e n h)⟩, oq_normative,e,fun u => nfail (u m n hm rfl)⟩

-- Russell's 2026 response, §3. A satisfiable set can be preserved
-- despite having a normative member.
theorem collective :
    Normative mixed ∧ (∃ m, Models (pair mixed p) m) ∧ NonNormative (pair mixed p) := by
  refine ⟨mixed_normative, ⟨⟨pq true,only false⟩,models_pair.mpr ⟨Or.inl rfl,rfl⟩⟩, ?_⟩
  apply preserved_iff.mpr
  intro m n h r
  have hp := preserved_iff.mp (modal_descriptive (p := p) True.intro) m n
    (models_pair.mp h).2 r
  exact models_pair.mpr ⟨Or.inl hp,hp⟩

-- §5.5. Mavrodes' counterexample uses DM2 and closure under negation.
theorem mavrodes :
    NonNormative (single (neg (dia q))) ∧ Normative (neg (obl q)) ∧
    Consequence (single (neg (dia q))) (neg (obl q)) ∧
    Unless (single (neg (dia q))) (neg (obl q)) ∧
    (∃ m, Models (single (neg (dia q))) m) := by
  have non : NonNormative (single (neg (dia q))) :=
    single_preserved (modal_descriptive True.intro)
  have e := single_entails (dm2 q)
  refine ⟨non,normative_neg oq_normative,e,must_meet_exception non e,?_⟩
  let b : Base Bool := ⟨Unit,(), fun _ _ => False⟩
  exact ⟨⟨b,only ()⟩,models_single.mpr (fun ⟨_,h⟩ => h)⟩

/- Boundary tests for the additional results. -/

-- An actual fact on its own does not force an obligation. This time
-- the shift is from a model of the premise where the obligation holds.
theorem actual_fact :
    NonNormative (single q) ∧ Normative (obl q) ∧
    ¬ Unless (single q) (obl q) ∧ ¬ Consequence (single q) (obl q) := by
  let b : Base Bool := ⟨Bool,true,(pq false).I⟩
  have non : NonNormative (single q) := single_preserved (modal_descriptive True.intro)
  have fails : ¬ Unless (single q) (obl q) := by
    intro u
    have h := u ⟨b,only true⟩ ⟨b,only false⟩ (models_single.mpr rfl) rfl
    exact Bool.noConfusion (h false rfl)
  exact ⟨non,oq_normative,fails,limited_normative non oq_normative fails⟩

-- A genuine bridging principle changes the status of the premises.
theorem bridge :
    Consequence (pair p (imp p (obl q))) (obl q) ∧
    Breakable Shift (Models (pair p (imp p (obl q)))) ∧
    ¬ Consequence (pair p (imp p (obl q))) (box q) := by
  let m : Model Bool := ⟨pq true,only true⟩
  let n : Model Bool := ⟨pq true,only false⟩
  have e : Consequence (pair p (imp p (obl q))) (obl q) :=
    fun _ h => (models_pair.mp h).2 (models_pair.mp h).1
  have hm : Models (pair p (imp p (obl q))) m :=
    models_pair.mpr ⟨rfl,fun _ => (singleton_obl _ _ _).mpr rfl⟩
  exact ⟨e, ⟨m,n,hm,rfl,fun hn => Bool.noConfusion (e n hn false rfl)⟩,
    fun h => Bool.noConfusion (h m hm false)⟩

-- A normative inner formula can always hold at the superb worlds
-- yet fail outside them. Its obligation is valid, its necessity fails.
theorem nested :
    Normative (imp q (perm q)) ∧
    Valid (obl (imp q (perm q))) ∧
    Valid (perm (imp q (perm q))) ∧
    ¬ Valid (box (imp q (perm q))) := by
  let b : Base Bool := ⟨Bool,true,(pq false).I⟩
  have e : Valid (obl (imp q (perm q))) := fun _ w hw h => ⟨w,hw,h⟩
  have fails : ¬ eval b.I (only false) (imp q (perm q)) true :=
    fun h => Bool.noConfusion ((singleton_perm b q false).mp (h rfl))
  refine ⟨⟨⟨b,only true⟩,⟨b,only false⟩,fun h => ⟨true,rfl,h⟩,rfl,fails⟩,
    e, ?_,fun h => fails (h ⟨b,only false⟩ true)⟩
  intro m
  obtain ⟨w,hw⟩ := m.std.inhabited
  exact ⟨w,hw,e m w hw⟩

-- If the actual world must always satisfy the standard, every actual
-- fact is permissible. This restricted semantics still permits a shift
-- to break a permission when the corresponding fact is actually false.
def ActualSuperb (m : Model A) : Prop := m.std.S m.base.actual

theorem actual_superb_variant :
    (∀ m, ActualSuperb m → Holds q m → Holds (perm q) m) ∧
    (∃ m, ActualSuperb m ∧ Holds q m ∧ ¬ Holds (box q) m) ∧
    (∃ m n, ActualSuperb m ∧ ActualSuperb n ∧ Shift m n ∧
      Holds (perm q) m ∧ ¬ Holds (perm q) n) := by
  let b : Base Bool := ⟨Bool,true,(pq false).I⟩
  refine ⟨fun m hs h => ⟨m.base.actual,hs,h⟩,
    ⟨⟨b,only true⟩,rfl,rfl,fun h => Bool.noConfusion (h false)⟩,?_⟩
  exact ⟨⟨pq false,allWorlds false⟩,⟨pq false,only false⟩,True.intro,rfl,rfl,
    ⟨true,True.intro,rfl⟩,fun h => Bool.noConfusion ((singleton_perm _ _ _).mp h)⟩

/- Mavrodes uses an agent's ability. Russell's possibility ranges over
   all of W. Here the action-feasible states F can be a proper subset.
   The tests quantify over arbitrary truth sets, equivalent to allowing
   a fresh letter an arbitrary interpretation on this frame. -/
namespace Ability

def Can (F X : W → Prop) : Prop := ∃ w, F w ∧ X w
def Ought (T : Standard W) (X : W → Prop) : Prop := ∀ w, T.S w → X w
def Permitted (T : Standard W) (X : W → Prop) : Prop := ∃ w, T.S w ∧ X w

theorem ought_implies_can_iff (T : Standard W) (F : W → Prop) :
    (∀ X, Ought T X → Can F X) ↔ ∃ w, T.S w ∧ F w := by
  constructor
  · intro h
    obtain ⟨w,hf,hs⟩ := h T.S (fun _ h => h)
    exact ⟨w,hs,hf⟩
  · rintro ⟨w,hs,hf⟩ X h
    exact ⟨w,hf,h w hs⟩

theorem permission_implies_can_iff (T : Standard W) (F : W → Prop) :
    (∀ X, Permitted T X → Can F X) ↔ ∀ w, T.S w → F w := by
  constructor
  · intro h w hw
    obtain ⟨v,hv,rfl⟩ := h (fun v => v = w) ⟨w,hw,rfl⟩
    exact hv
  · rintro h X ⟨w,hs,hx⟩
    exact ⟨w,h w hs,hx⟩

theorem disjoint :
    ∃ (T : Standard Bool) (F X : Bool → Prop),
      (∃ w, F w) ∧ Ought T X ∧ ¬ Can F X := by
  refine ⟨only true,(· = false),(· = true),⟨false,rfl⟩,fun _ h => h,?_⟩
  rintro ⟨_,rfl,h⟩
  exact Bool.noConfusion h

theorem partial_overlap :
    ∃ (T : Standard Bool) (F : Bool → Prop),
      (∀ X, Ought T X → Can F X) ∧ ¬ (∀ X, Permitted T X → Can F X) := by
  refine ⟨allWorlds false,(· = false),
    (ought_implies_can_iff _ _).mpr ⟨false,True.intro,rfl⟩,?_⟩
  intro h
  exact Bool.noConfusion ((permission_implies_can_iff _ _).mp h true True.intro)

-- This consequence is stronger in content than the displayed DM2.
-- It follows from interpreting inability as impossibility at every world.
theorem impossibility_forces_opposite (φ : Fml A) :
    Entails (Holds (neg (dia φ))) (Holds (obl (neg φ))) :=
  fun _ hn w _ hp => hn ⟨w,hp⟩

end Ability

/- Additional model reduction. In this DML, agreement on all letters
   suffices to identify worlds inside one model. The reduced standard
   is the image of S, with no need to choose representatives. The same
   compression of the base works simultaneously on both sides of a shift. -/
namespace Reduction

def Reduced (b : Base A) : Prop :=
  ∀ w v, (∀ a, b.I a w ↔ b.I a v) → w = v

def Profile (b : Base A) := {f : A → Prop // ∃ w, f = fun a => b.I a w}

def code (b : Base A) (w : b.W) : Profile b :=
  ⟨fun a => b.I a w, w, rfl⟩

def quotientBase (b : Base A) : Base A :=
  ⟨Profile b, code b b.actual, fun a v => v.val a⟩

theorem onto (b : Base A) (v : Profile b) : ∃ w, code b w = v := by
  obtain ⟨f,w,rfl⟩ := v
  exact ⟨w,rfl⟩

theorem reduced (b : Base A) : Reduced (quotientBase b) := by
  intro w v h
  exact Subtype.ext (funext fun a => propext (h a))

def image (b : Base A) (S : Standard b.W) : Standard (Profile b) where
  S := fun v => ∃ w, S.S w ∧ code b w = v
  inhabited := by
    obtain ⟨w,hw⟩ := S.inhabited
    exact ⟨code b w,w,hw,rfl⟩

def compress (m : Model A) : Model A :=
  ⟨quotientBase m.base,image m.base m.std⟩

theorem eval_compress (b : Base A) (S : Standard b.W) (φ : Fml A) (w : b.W) :
    eval (quotientBase b).I (image b S) φ (code b w) ↔ eval b.I S φ w := by
  induction φ generalizing w with
  | atom => exact Iff.rfl
  | neg φ ih => exact not_congr (ih w)
  | conj φ ψ ih jh => exact and_congr (ih w) (jh w)
  | disj φ ψ ih jh => exact or_congr (ih w) (jh w)
  | imp φ ψ ih jh => exact imp_congr (ih w) (jh w)
  | box φ ih =>
    refine ⟨fun h u => (ih u).mp (h (code b u)), ?_⟩
    intro h v
    obtain ⟨u,rfl⟩ := onto b v
    exact (ih u).mpr (h u)
  | dia φ ih =>
    constructor
    · rintro ⟨v,h⟩
      obtain ⟨u,rfl⟩ := onto b v
      exact ⟨u,(ih u).mp h⟩
    · rintro ⟨u,h⟩
      exact ⟨code b u,(ih u).mpr h⟩
  | obl φ ih =>
    refine ⟨fun h u hu => (ih u).mp (h (code b u) ⟨u,hu,rfl⟩), ?_⟩
    rintro h _ ⟨u,hu,rfl⟩
    exact (ih u).mpr (h u hu)
  | perm φ ih =>
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,h⟩
      exact ⟨u,hu,(ih u).mp h⟩
    · rintro ⟨u,hu,h⟩
      exact ⟨code b u,⟨u,hu,rfl⟩,(ih u).mpr h⟩

theorem holds_compress (m : Model A) (φ : Fml A) :
    Holds φ (compress m) ↔ Holds φ m :=
  eval_compress m.base m.std φ m.base.actual

theorem models_compress (m : Model A) (Γ : Theory A) :
    Models Γ (compress m) ↔ Models Γ m :=
  ⟨fun h φ hg => (holds_compress m φ).mp (h φ hg),
   fun h φ hg => (holds_compress m φ).mpr (h φ hg)⟩

theorem shift_compress {m n : Model A} (h : Shift m n) : Shift (compress m) (compress n) :=
  congrArg quotientBase h

theorem reduced_consequence (Γ : Theory A) (φ : Fml A) :
    Consequence Γ φ ↔ ∀ m, Reduced m.base → Models Γ m → Holds φ m := by
  constructor
  · exact fun h m _ hm => h m hm
  · intro h m hm
    exact (holds_compress m φ).mp (h _ (reduced m.base) ((models_compress m Γ).mpr hm))

theorem reduced_exception (Γ : Theory A) (φ : Fml A) :
    Unless Γ φ ↔ ∀ m n, Reduced m.base → Models Γ m → Shift m n → Holds φ n := by
  constructor
  · exact fun h m n _ hm r => h m n hm r
  · intro h m n hm r
    exact (holds_compress n φ).mp (h (compress m) (compress n) (reduced m.base)
      ((models_compress m Γ).mpr hm) (shift_compress r))

theorem reduced_breakability {F : Model A → Prop}
    (e : ∀ m, F (compress m) ↔ F m) :
    Breakable Shift F ↔ ∃ m n, Reduced m.base ∧ F m ∧ Shift m n ∧ ¬ F n := by
  constructor
  · rintro ⟨m,n,hm,r,hn⟩
    exact ⟨compress m,compress n,reduced m.base,(e m).mpr hm,shift_compress r,
      fun h => hn ((e n).mp h)⟩
  · rintro ⟨m,n,_,hm,r,hn⟩
    exact ⟨m,n,hm,r,hn⟩

theorem reduced_normative (φ : Fml A) :
    Normative φ ↔ ∃ m n, Reduced m.base ∧ Holds φ m ∧ Shift m n ∧ ¬ Holds φ n :=
  reduced_breakability (fun m => holds_compress m φ)

theorem reduced_premises (Γ : Theory A) :
    Breakable Shift (Models Γ) ↔
      ∃ m n, Reduced m.base ∧ Models Γ m ∧ Shift m n ∧ ¬ Models Γ n :=
  reduced_breakability (fun m => models_compress m Γ)

-- A reduced frame embeds into the Boolean valuation space.
-- For n letters that space has 2^n elements.
theorem boolean_bound (b : Base A) (h : Reduced b) :
    ∃ f : b.W → (A → Bool), ∀ w v, f w = f v → w = v := by
  classical
  refine ⟨fun w a => decide (b.I a w), ?_⟩
  intro w v he
  apply h
  intro a
  have hd : decide (b.I a w) = decide (b.I a v) := congrFun he a
  exact ⟨fun hw => of_decide_eq_true (hd.symm.trans (decide_eq_true hw)),
         fun hv => of_decide_eq_true (hd.trans (decide_eq_true hv))⟩

end Reduction

/- A further result for arbitrary DML conclusions. Build a modal formula
   saying that the conclusion survives all choices of the standard. -/
namespace Elimination

def symbols : Fml A → List A
  | atom a => [a]
  | neg x | box x | dia x | obl x | perm x => symbols x
  | conj x y | disj x y | imp x y => symbols x ++ symbols y

-- There are no nullary constants in Fml. Choose one letter for tautologies.
def first : Fml A → A
  | atom a => a
  | neg x | box x | dia x | obl x | perm x => first x
  | conj x _ | disj x _ | imp x _ => first x

def top (a : A) := imp (atom a) (atom a)

def branch (a : A) (yes no : Fml A) :=
  disj (conj (atom a) yes) (conj (neg (atom a)) no)

-- All Boolean tests on the supplied list of letters. Repetition is harmless.
def tests (a : A) : List A → List (Fml A)
  | [] => [top a, neg (top a)]
  | x :: xs =>
    let tail := tests a xs
    tail.flatMap fun yes => tail.map fun no => branch x yes no

def Same (I : A → W → Prop) (xs : List A) (w v : W) : Prop :=
  ∀ a, a ∈ xs → (I a w ↔ I a v)

theorem same_cons (I : A → W → Prop) (x : A) (xs : List A) (w v : W) :
    Same I (x :: xs) w v ↔ ((I x w ↔ I x v) ∧ Same I xs w v) := by
  constructor
  · intro h
    exact ⟨h x (by simp), fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
  · rintro ⟨hx,hs⟩ a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact hx
    · exact hs _ h

theorem same_left {I : A → W → Prop} {w v : W} {xs ys : List A}
    (h : Same I (xs ++ ys) w v) : Same I xs w v :=
  fun a ha => h a (List.mem_append.mpr (Or.inl ha))

theorem same_right {I : A → W → Prop} {w v : W} {xs ys : List A}
    (h : Same I (xs ++ ys) w v) : Same I ys w v :=
  fun a ha => h a (List.mem_append.mpr (Or.inr ha))

theorem same_eval (I : A → W → Prop) (T : Standard W) (x : Fml A)
    (w v : W) (h : Same I (symbols x) w v) : eval I T x w ↔ eval I T x v := by
  induction x with
  | atom a => exact h a (by simp [symbols])
  | neg x ih => exact not_congr (ih h)
  | conj x y ih jh => exact and_congr (ih (same_left h)) (jh (same_right h))
  | disj x y ih jh => exact or_congr (ih (same_left h)) (jh (same_right h))
  | imp x y ih jh => exact imp_congr (ih (same_left h)) (jh (same_right h))
  | box | dia | obl | perm => exact Iff.rfl

theorem tests_modal (a : A) (xs : List A) :
    ∀ d, d ∈ tests a xs → ModalOnly d := by
  induction xs with
  | nil =>
    intro d hd
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;> exact ⟨True.intro,True.intro⟩
  | cons x xs ih =>
    intro d hd
    obtain ⟨yes,hy,hm⟩ := List.mem_flatMap.mp hd
    obtain ⟨no,hn,rfl⟩ := List.mem_map.mp hm
    exact ⟨⟨True.intro,ih _ hy⟩,⟨True.intro,ih _ hn⟩⟩

-- One test describes exactly the truth profiles realized in any
-- selected subset of the worlds, including the empty subset.
theorem tests_complete (a : A) (xs : List A) (I : A → W → Prop)
    (S : Standard W) (F : W → Prop) :
    ∃ d, d ∈ tests a xs ∧ ∀ w,
      eval I S d w ↔ ∃ v, F v ∧ Same I xs w v := by
  induction xs generalizing F with
  | nil =>
    rcases Classical.em (∃ v, F v) with ⟨v,hv⟩|hn
    · refine ⟨top a,by simp [tests],fun _ => ⟨?_,fun _ h => h⟩⟩
      exact fun _ => ⟨v,hv,fun _ h => False.elim (List.not_mem_nil h)⟩
    · refine ⟨neg (top a),by simp [tests],fun _ => ⟨?_,?_⟩⟩
      · exact fun h => False.elim (h (fun e => e))
      · exact fun ⟨v,hv,_⟩ => False.elim (hn ⟨v,hv⟩)
  | cons x xs ih =>
    obtain ⟨yes,hy,ey⟩ := ih (fun v => F v ∧ I x v)
    obtain ⟨no,hn,en⟩ := ih (fun v => F v ∧ ¬ I x v)
    refine ⟨branch x yes no,
      List.mem_flatMap.mpr ⟨yes,hy,List.mem_map.mpr ⟨no,hn,rfl⟩⟩,?_⟩
    intro w
    constructor
    · rintro (⟨hw,hold⟩|⟨hw,hold⟩)
      · obtain ⟨v,⟨hv,hx⟩,rest⟩ := (ey w).mp hold
        exact ⟨v,hv,(same_cons I x xs w v).mpr ⟨⟨fun _ => hx,fun _ => hw⟩,rest⟩⟩
      · obtain ⟨v,⟨hv,hx⟩,rest⟩ := (en w).mp hold
        exact ⟨v,hv,(same_cons I x xs w v).mpr
          ⟨⟨fun h => False.elim (hw h), fun h => False.elim (hx h)⟩,rest⟩⟩
    · rintro ⟨v,hv,h⟩
      obtain ⟨hx,rest⟩ := (same_cons I x xs w v).mp h
      rcases Classical.em (I x w) with hw|hw
      · exact Or.inl ⟨hw,(ey w).mpr ⟨v,⟨hv,hx.mp hw⟩,rest⟩⟩
      · exact Or.inr ⟨hw,(en w).mpr ⟨v,⟨hv,fun e => hw (hx.mpr e)⟩,rest⟩⟩

-- Relativize the deontic quantifiers to the selected worlds.
def rel (d : Fml A) : Fml A → Fml A
  | atom a => atom a
  | neg x => neg (rel d x)
  | conj x y => conj (rel d x) (rel d y)
  | disj x y => disj (rel d x) (rel d y)
  | imp x y => imp (rel d x) (rel d y)
  | box x => box (rel d x)
  | dia x => dia (rel d x)
  | obl x => box (imp d (rel d x))
  | perm x => dia (conj d (rel d x))

theorem rel_modal {d : Fml A} (hd : ModalOnly d) (x : Fml A) :
    ModalOnly (rel d x) := by
  induction x with
  | atom => exact True.intro
  | neg x ih | box x ih | dia x ih => exact ih
  | conj x y ih jh | disj x y ih jh | imp x y ih jh => exact ⟨ih,jh⟩
  | obl x ih | perm x ih => exact ⟨hd,ih⟩

-- Every superb world passes the test and each passing world agrees
-- on the relevant letters with some superb world.
def Captures (I : A → W → Prop) (S T : Standard W) (d : Fml A) (xs : List A) : Prop :=
  (∀ w, T.S w → eval I S d w) ∧
  (∀ w, eval I S d w → ∃ v, T.S v ∧ Same I xs w v)

theorem capture_left {I : A → W → Prop} {S T : Standard W}
    {d : Fml A} {xs ys : List A} (h : Captures I S T d (xs ++ ys)) :
    Captures I S T d xs := by
  refine ⟨h.1,?_⟩
  intro w hw
  obtain ⟨v,hv,e⟩ := h.2 w hw
  exact ⟨v,hv,same_left e⟩

theorem capture_right {I : A → W → Prop} {S T : Standard W}
    {d : Fml A} {xs ys : List A} (h : Captures I S T d (xs ++ ys)) :
    Captures I S T d ys := by
  refine ⟨h.1,?_⟩
  intro w hw
  obtain ⟨v,hv,e⟩ := h.2 w hw
  exact ⟨v,hv,same_right e⟩

theorem rel_correct (I : A → W → Prop) (S T : Standard W) (d x : Fml A)
    (h : Captures I S T d (symbols x)) (w : W) :
    eval I S (rel d x) w ↔ eval I T x w := by
  induction x generalizing w with
  | atom => exact Iff.rfl
  | neg x ih => exact not_congr (ih h w)
  | conj x y ih jh =>
    exact and_congr (ih (capture_left h) w) (jh (capture_right h) w)
  | disj x y ih jh =>
    exact or_congr (ih (capture_left h) w) (jh (capture_right h) w)
  | imp x y ih jh =>
    exact imp_congr (ih (capture_left h) w) (jh (capture_right h) w)
  | box x ih => exact forall_congr' (ih h)
  | dia x ih => exact exists_congr (ih h)
  | obl x ih =>
    refine ⟨fun e v hv => (ih h v).mp (e v (h.1 v hv)), ?_⟩
    intro e u hu
    obtain ⟨v,hv,same⟩ := h.2 u hu
    exact (ih h u).mpr ((same_eval I T x u v same).mpr (e v hv))
  | perm x ih =>
    constructor
    · rintro ⟨u,hu,e⟩
      obtain ⟨v,hv,same⟩ := h.2 u hu
      exact ⟨v,hv,(same_eval I T x u v same).mp ((ih h u).mp e)⟩
    · rintro ⟨v,hv,e⟩
      exact ⟨v,h.1 v hv,(ih h v).mpr e⟩

-- An empty predicate cannot select a standard. Guard each test by
-- its being realized at some world before conjoining the checks.
def combine (x : Fml A) : List (Fml A) → Fml A
  | [] => top (first x)
  | d :: ds => conj (imp (dia d) (rel d x)) (combine x ds)

def condition (x : Fml A) : Fml A := combine x (tests (first x) (symbols x))

theorem combine_modal (x : Fml A) (ds : List (Fml A))
    (h : ∀ d, d ∈ ds → ModalOnly d) : ModalOnly (combine x ds) := by
  induction ds with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons d ds ih =>
    have hd := h d (by simp)
    exact ⟨⟨hd,rel_modal hd x⟩,ih (fun v hv => h v (List.mem_cons_of_mem _ hv))⟩

theorem condition_modal (x : Fml A) : ModalOnly (condition x) :=
  combine_modal x _ (tests_modal _ _)

theorem combine_semantics (I : A → W → Prop) (S : Standard W)
    (x : Fml A) (ds : List (Fml A)) (w : W) :
    eval I S (combine x ds) w ↔ ∀ d, d ∈ ds →
       (∃ v, eval I S d v) → eval I S (rel d x) w := by
  induction ds with
  | nil => exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun _ e => e⟩
  | cons d ds ih =>
    constructor
    · intro h y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact h.1
      · exact ih.mp h.2 y hy
    · intro h
      exact ⟨h d (by simp),ih.mpr (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

-- For each M, the output formula tests the original formula at every
-- standard on M's base. No restriction to finitely many worlds is used.
theorem condition_semantics (x : Fml A) (m : Model A) :
    Holds (condition x) m ↔ ∀ T : Standard m.base.W, Holds x ⟨m.base,T⟩ := by
  unfold condition Holds
  rw [combine_semantics]
  constructor
  · intro h T
    obtain ⟨d,hd,spec⟩ := tests_complete (first x) (symbols x) m.base.I m.std T.S
    have matchT : Captures m.base.I m.std T d (symbols x) :=
      ⟨fun w hw => (spec w).mpr ⟨w,hw,fun _ _ => Iff.rfl⟩,fun w => (spec w).mp⟩
    obtain ⟨w,hw⟩ := T.inhabited
    exact (rel_correct m.base.I m.std T d x matchT m.base.actual).mp
      (h d hd ⟨w,matchT.1 w hw⟩)
  · intro h d _ realized
    let T : Standard m.base.W := ⟨eval m.base.I m.std d,realized⟩
    have matchT : Captures m.base.I m.std T d (symbols x) :=
      ⟨fun _ hw => hw,fun w hw => ⟨w,hw,fun _ _ => Iff.rfl⟩⟩
    exact (rel_correct m.base.I m.std T d x matchT m.base.actual).mpr (h T)

theorem condition_exception (Γ : Theory A) (x : Fml A) :
    Consequence Γ (condition x) ↔ Unless Γ x := by
  constructor
  · intro h
    rintro ⟨b,S⟩ ⟨b',T⟩ hg r
    change b = b' at r
    subst b'
    exact (condition_semantics _ _).mp (h _ hg) T
  · intro h m hg
    exact (condition_semantics x m).mpr (fun T => h m ⟨m.base,T⟩ hg rfl)

theorem eliminate {Γ : Theory A} (h : NonNormative Γ) (x : Fml A) :
    Consequence Γ x ↔ Consequence Γ (condition x) :=
  (unless_iff h).symm.trans (condition_exception Γ x).symm

theorem weakest (x : Fml A) :
    ModalOnly (condition x) ∧ Entails (Holds (condition x)) (Holds x) ∧
    ∀ y, Descriptive y → Entails (Holds y) (Holds x) →
      Entails (Holds y) (Holds (condition x)) := by
  refine ⟨condition_modal x,?_,?_⟩
  · rintro ⟨b,S⟩ h
    exact (condition_semantics _ _).mp h S
  · intro y hy h m hm
    exact (eliminate (single_preserved hy) x).mp (single_entails h) m (models_single.mpr hm)

-- Three explicit simplifications of the (potentially large) output.
theorem prior_condition {x y : Fml A} (hx : Descriptive x) (hy : Descriptive y) :
    Equivalent (condition (disj x (obl y))) (disj x (box y)) := by
  intro m
  rw [condition_semantics]
  constructor
  · intro h
    rcases Classical.em (Holds x m) with a|a
    · exact Or.inl a
    · refine Or.inr ?_
      intro w
      have negx : ¬ Holds x ⟨m.base,only w⟩ :=
        fun h' => a (preserve_one hx m.base.I (only w) m.std m.base.actual h')
      have ho := Or.resolve_left (h (only w)) negx
      exact preserve_one hy m.base.I (only w) m.std w (ho w rfl)
  · rintro (h|h) T
    · exact Or.inl (preserve_one hx m.base.I m.std T m.base.actual h)
    · exact Or.inr (fun w _ => preserve_one hy m.base.I m.std T w (h w))

theorem mavrodes_condition {x : Fml A} (hx : Descriptive x) :
    Equivalent (condition (neg (obl x))) (neg (dia x)) := by
  intro m
  rw [condition_semantics]
  constructor
  · rintro h ⟨w,e⟩
    exact h (only w) ((singleton_obl m.base x w).mpr (preserve_one hx _ _ _ w e))
  · intro h T ho
    obtain ⟨w,hw⟩ := T.inhabited
    exact h ⟨w,preserve_one hx m.base.I T m.std w (ho w hw)⟩

-- A normative conditional. Testing it at singleton standards forces
-- the ordinary implication everywhere. A nonempty standard suffices
-- for the converse.
theorem conditional_condition {x y : Fml A} (hx : Descriptive x) (hy : Descriptive y) :
    Equivalent (condition (imp (obl x) (perm y))) (box (imp x y)) := by
  intro m
  rw [condition_semantics]
  constructor
  · intro h w hw
    have ho := (singleton_obl m.base x w).mpr (preserve_one hx _ _ _ w hw)
    have hp := (singleton_perm m.base y w).mp (h (only w) ho)
    exact preserve_one hy m.base.I (only w) m.std w hp
  · intro h T ho
    obtain ⟨w,hw⟩ := T.inhabited
    have a := preserve_one hx m.base.I T m.std w (ho w hw)
    exact ⟨w,hw,preserve_one hy m.base.I m.std T w (h w a)⟩

-- A collectively descriptive premise set can itself be translated
-- into the modal fragment, even with normative individual members.
def eraseTheory (Γ : Theory A) : Theory A := fun y => ∃ x, Γ x ∧ erase x = y

def uniform (b : Base A) : Model A := ⟨b,allWorlds b.actual⟩

theorem erase_theory_semantics (Γ : Theory A) (m : Model A) :
    Models (eraseTheory Γ) m ↔ Models Γ (uniform m.base) := by
  constructor
  · intro h x hx
    exact (erase_semantics _ m.std m.base.actual x _).mp (h _ ⟨x,hx,rfl⟩)
  · rintro h _ ⟨x,hx,rfl⟩
    exact (erase_semantics _ m.std m.base.actual x _).mpr (h x hx)

theorem erase_theory_equivalent {Γ : Theory A} (h : NonNormative Γ) (m : Model A) :
    Models (eraseTheory Γ) m ↔ Models Γ m :=
  (erase_theory_semantics Γ m).trans
    ⟨fun hm => preserved_iff.mp h (uniform m.base) m hm rfl,
     fun hm => preserved_iff.mp h m (uniform m.base) hm rfl⟩

-- For modal formulas without O or P, the evaluator never consults S.
-- Quantification here ranges over bases alone.
def ModalConsequence (Γ : Theory A) (x : Fml A) : Prop :=
  ∀ b, Models Γ (uniform b) → Holds x (uniform b)

theorem modal_reduction {Γ : Theory A} (h : NonNormative Γ) (x : Fml A) :
    (∀ y, eraseTheory Γ y → ModalOnly y) ∧ ModalOnly (condition x) ∧
    (Consequence Γ x ↔ ModalConsequence (eraseTheory Γ) (condition x)) := by
  refine ⟨?_,condition_modal x,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact erase_modal y
  · rw [eliminate h x]
    constructor
    · intro e b hm
      exact e (uniform b) ((erase_theory_equivalent h _).mp hm)
    · intro e m hm
      have hu := (erase_theory_equivalent h (uniform m.base)).mpr
        (preserved_iff.mp h m (uniform m.base) hm rfl)
      exact preserved_iff.mp (modal_descriptive (condition_modal x))
        (uniform m.base) m (e m.base hu) rfl

end Elimination
end DML
end Reconstruction

end Philosophy.Arguments.IsOught
end
