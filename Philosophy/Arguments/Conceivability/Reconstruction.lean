module

public import Std

/-!
# Anselm and Gaunilo — The greatest conceivable being

Does describing something greater than every actual rival give us a candidate no conceivable
rival can surpass?
-/

@[expose] public section
namespace Philosophy.Arguments.Conceivability

namespace Reconstruction

/-- Candidates in thought need not have an actual instance. -/
structure Field (A : Type) where
  conceived : A → Prop
  actual : A → Prop
  greater : A → A → Prop
  asReal : A → A → Prop

variable {A : Type} (f : Field A) (kind : A → Prop)

def Eligible (x : A) : Prop := kind x ∧ f.conceived x

def Maximal (x : A) : Prop :=
  Eligible f kind x ∧ ¬ ∃ y, Eligible f kind y ∧ f.greater y x

def RicherThanActual (x : A) : Prop :=
  Eligible f kind x ∧ ∀ y, kind y → f.actual y → f.greater x y

def Imagine : Prop :=
  ∀ x, Eligible f kind x → ¬ f.actual x → ∃ y, f.conceived y ∧ f.asReal x y

def Retain : Prop :=
  ∀ x y, Eligible f kind x → ¬ f.actual x → f.conceived y → f.asReal x y → kind y

def Premium : Prop :=
  ∀ x y, Eligible f kind x → ¬ f.actual x → f.conceived y → f.asReal x y → f.greater y x

def Improve : Prop :=
  ∀ x, Eligible f kind x → ¬ f.actual x → ∃ y, Eligible f kind y ∧ f.greater y x

theorem improvement (im : Imagine f kind) (keep : Retain f kind) (up : Premium f kind) :
    Improve f kind := by
  intro x e h
  obtain ⟨y, c, r⟩ := im x e h
  exact ⟨y, ⟨keep x y e h c r, c⟩, up x y e h c r⟩

/-- Exact force of the composite premise. No requirement that a maximum exists. -/
theorem improvement_iff :
    Improve f kind ↔ ∀ x, Maximal f kind x → f.actual x := by
  constructor
  · intro imp x top
    exact Classical.byContradiction fun h => top.2 (imp x top.1 h)
  · intro real x e h
    exact Classical.byContradiction fun k => h (real x ⟨e, k⟩)

/-- The same derivation covers a restricted class if every premise transfers. -/
theorem proslogion (understood : ∃ x, Maximal f kind x)
    (im : Imagine f kind) (keep : Retain f kind) (up : Premium f kind) :
    ∃ x, Maximal f kind x ∧ f.actual x := by
  obtain ⟨x, top⟩ := understood
  exact ⟨x, top, (improvement_iff f kind).mp (improvement f kind im keep up) x top⟩

theorem same_candidate (strict : ∀ x, ¬ f.greater x x)
    (x : A) (e : Eligible f kind x) (h : ¬ f.actual x) (self : f.asReal x x) :
    ¬ Premium f kind :=
  fun up => strict x (up x x e h e.2 self)

/-- If improvements cannot continue indefinitely, every unreal candidate
    is outranked by an actual one. The measure counts room to improve. -/
theorem reaches_actual (imp : Improve f kind)
    (trans : ∀ x y z, f.greater z y → f.greater y x → f.greater z x)
    (room : A → Nat)
    (down : ∀ x y, Eligible f kind x → Eligible f kind y → f.greater y x → room y < room x)
    (x : A) (e : Eligible f kind x) (h : ¬ f.actual x) :
    ∃ y, Eligible f kind y ∧ f.actual y ∧ f.greater y x := by
  suffices aux : ∀ n a, room a < n → Eligible f kind a → ¬ f.actual a →
      ∃ y, Eligible f kind y ∧ f.actual y ∧ f.greater y a from
    aux (room x + 1) x (Nat.lt_succ_self _) e h
  intro n
  induction n with
  | zero => intro a bound; exact False.elim (Nat.not_lt_zero _ bound)
  | succ n ih =>
    intro a bound ea ha
    obtain ⟨b, eb, gt⟩ := imp a ea ha
    by_cases actual : f.actual b
    · exact ⟨b, eb, actual, gt⟩
    obtain ⟨c, ec, ac, cb⟩ := ih b
      (Nat.lt_of_lt_of_le (down a b ea eb gt) (Nat.le_of_lt_succ bound)) eb actual
    exact ⟨c, ec, ac, trans a b c cb gt⟩

def any (_ : Nat) : Prop := True
def island (n : Nat) : Prop := n ≤ 1

/-- Two islands of rank 0 or 1, and a third, unclassified-as-island candidate. -/
def finiteCase : Field Nat where
  conceived n := n ≤ 2
  actual n := n = 2
  greater m n := n < m
  asReal n m := m = n + 1

theorem finite_imagine (k : Nat → Prop) : Imagine finiteCase k := by
  intro n e h
  have h1 : n ≤ 2 := e.2
  change n ≠ 2 at h
  exact ⟨n+1, show n+1 ≤ 2 by omega, rfl⟩

theorem finite_premium (k : Nat → Prop) : Premium finiteCase k := by
  intro n m _ _ _ eq
  change m = n+1 at eq
  exact eq.symm ▸ Nat.lt_succ_self n

theorem compatible :
    (∃ x, Maximal finiteCase any x ∧ finiteCase.actual x) ∧
    Imagine finiteCase any ∧ Retain finiteCase any ∧ Premium finiteCase any ∧
    (∃ x, Eligible finiteCase any x ∧ ¬ finiteCase.actual x) := by
  refine ⟨⟨2, ⟨⟨trivial, Nat.le_refl _⟩, ?_⟩, rfl⟩, finite_imagine any,
    fun _ _ _ _ _ _ => trivial, finite_premium any, ⟨1, ⟨trivial, Nat.le_succ _⟩, show 1 ≠ 2 by decide⟩⟩
  rintro ⟨m, e, gt⟩
  exact Nat.not_lt.mpr e.2 gt

theorem restriction_fails :
    Maximal finiteCase island 1 ∧ ¬ finiteCase.actual 1 ∧
    Imagine finiteCase island ∧ Premium finiteCase island ∧ ¬ Retain finiteCase island := by
  have e : Eligible finiteCase island 1 := ⟨Nat.le_refl _, Nat.le_succ _⟩
  refine ⟨⟨e, ?_⟩, show 1 ≠ 2 by decide, finite_imagine island, finite_premium island, ?_⟩
  · rintro ⟨m, em, gt⟩
    exact Nat.not_lt.mpr em.1 gt
  · exact fun k => (show ¬ 2 ≤ 1 by decide) (k 1 2 e (show 1 ≠ 2 by decide) (Nat.le_refl _) rfl)

/-- All natural amounts of wealth can be presented in thought. Only zero is actual. -/
def openScale : Field Nat where
  conceived _ := True
  actual n := n = 0
  greater m n := n < m
  asReal n m := m = n+1

theorem lost_island :
    RicherThanActual openScale any 1 ∧ ¬ openScale.actual 1 ∧
    (∃ n, openScale.actual n) ∧ Imagine openScale any ∧
    Retain openScale any ∧ Premium openScale any ∧ ¬ ∃ n, Maximal openScale any n := by
  refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, show 1 ≠ 0 by decide, ⟨0, rfl⟩,
    fun n _ _ => ⟨n+1, trivial, rfl⟩, fun _ _ _ _ _ _ => trivial, ?_, ?_⟩
  · intro m _ h
    change m = 0 at h
    subst m
    exact Nat.lt_succ_self _
  · intro n m _ _ _ h
    change m = n+1 at h
    subst m
    exact Nat.lt_succ_self _
  · rintro ⟨n, top⟩
    exact top.2 ⟨n+1, ⟨trivial, trivial⟩, Nat.lt_succ_self _⟩

def single (can : Prop) : Field Unit where
  conceived _ := True
  actual _ := False
  greater _ _ := False
  asReal _ _ := can

def allUnits : Unit → Prop := fun _ => True

theorem no_premium :
    Maximal (single True) allUnits () ∧ ¬ (single True).actual () ∧
    Imagine (single True) allUnits ∧ Retain (single True) allUnits ∧
    ¬ Premium (single True) allUnits := by
  have e : Eligible (single True) allUnits () := ⟨trivial, trivial⟩
  exact ⟨⟨e, fun ⟨_, _, h⟩ => h⟩, id, fun _ _ _ => ⟨(), trivial, trivial⟩,
    fun _ _ _ _ _ _ => trivial, same_candidate _ _ (fun _ => id) () e id trivial⟩

theorem no_imagination :
    Maximal (single False) allUnits () ∧ ¬ (single False).actual () ∧
    Premium (single False) allUnits ∧ Retain (single False) allUnits ∧
    ¬ Imagine (single False) allUnits :=
  ⟨⟨⟨trivial, trivial⟩, fun ⟨_, _, h⟩ => h⟩, id, fun _ _ _ _ _ h => h,
    fun _ _ _ _ _ _ => trivial,
    fun im => let ⟨_, _, h⟩ := im () ⟨trivial, trivial⟩ id; h⟩

end Reconstruction

end Philosophy.Arguments.Conceivability
end
