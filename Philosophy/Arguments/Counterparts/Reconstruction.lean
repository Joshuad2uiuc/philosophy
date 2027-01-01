module

public import Std

/-!
# Lewis — Counterparts and accidental properties

Could the same hand have five fingers in one possible world and six in another?
-/

@[expose] public section
namespace Philosophy.Arguments.Counterparts

namespace Reconstruction

/-- Properties indexed by Nat are just those under the intrinsic reading.
    An object can occur in many worlds before the argument has been made. -/
structure Scene (W A : Type) where
  atWorld : W → A → Prop
  has : W → A → Nat → Prop

variable {W A : Type} (s : Scene W A)

def Intrinsic : Prop :=
  ∃ traits : A → Nat → Prop, ∀ w x i, s.atWorld w x → (s.has w x i ↔ traits x i)

def AgreeOnOverlap : Prop :=
  ∀ u v x i, s.atWorld u x → s.atWorld v x → (s.has u x i ↔ s.has v x i)

def Disjoint : Prop :=
  ∀ u v x, s.atWorld u x → s.atWorld v x → u = v

theorem compatibility : Intrinsic s ↔ AgreeOnOverlap s := by
  constructor
  · rintro ⟨p, fits⟩ u v x i a b
    exact (fits u x i a).trans (fits v x i b).symm
  · intro same
    refine ⟨fun x i => ∃ v, s.atWorld v x ∧ s.has v x i, ?_⟩
    intro w x i a
    constructor
    · exact fun h => ⟨w, a, h⟩
    · rintro ⟨v, b, h⟩
      exact (same v w x i b a).mp h

theorem safe_disjoint (sep : Disjoint s) : Intrinsic s := by
  apply (compatibility s).mpr
  intro u v x i a b
  rw [sep u v x a b]

inductive Claim where
  | test (i : Nat)
  | neg (p : Claim)
  | both (p q : Claim)
  | may (p : Claim)

/-- One individual tracked through any finite nesting of de re modalities. -/
def trueAt (c : A → A → Prop) (u : W) (x : A) : Claim → Prop
  | .test i => s.has u x i
  | .neg p => ¬ trueAt c u x p
  | .both p q => trueAt c u x p ∧ trueAt c u x q
  | .may p => ∃ v y, s.atWorld v y ∧ c x y ∧ trueAt c v y p

def Accidental (c : A → A → Prop) (u : W) (x : A) (i : Nat) : Prop :=
  s.atWorld u x ∧ trueAt s c u x (.both (.test i) (.may (.neg (.test i))))

theorem no_double_life (plain : Intrinsic s) {c : A → A → Prop}
    {u : W} {x : A} {i : Nat} (varies : Accidental s c u x i) :
    ∃ v y, s.atWorld v y ∧ c x y ∧ x ≠ y ∧ ¬ s.has v y i := by
  obtain ⟨present, here, v, y, there, rep, lacks⟩ := varies
  refine ⟨v, y, there, rep, ?_, lacks⟩
  intro eq
  subst y
  exact lacks (((compatibility s).mp plain u v x i present there).mp here)

theorem identity_iff :
    Intrinsic s ↔ ∀ u x i, ¬ Accidental s Eq u x i := by
  constructor
  · intro plain u x i h
    obtain ⟨_, _, _, eq, ne, _⟩ := no_double_life s plain h
    exact ne eq
  · intro fixed
    apply (compatibility s).mpr
    intro u v x i hu hv
    constructor
    · intro now
      exact Classical.byContradiction fun no =>
        fixed u x i ⟨hu, now, v, x, hv, rfl, no⟩
    · intro now
      exact Classical.byContradiction fun no =>
        fixed v x i ⟨hv, now, u, x, hu, rfl, no⟩

/-- Separate each occurrence into a world-bound bearer. The old object
    coordinate connects representatives across worlds. -/
def splitScene : Scene W (W × A) where
  atWorld v p := v = p.1 ∧ s.atWorld v p.2
  has _ p i := s.has p.1 p.2 i

def counterpart (p q : W × A) : Prop := p.2 = q.2

theorem split_laws :
    Disjoint (splitScene s) ∧ Intrinsic (splitScene s) ∧
    (∀ u p q, (splitScene s).atWorld u p → (splitScene s).atWorld u q →
      counterpart p q → p = q) := by
  have sep : Disjoint (splitScene s) := fun _ _ _ a b => a.1.trans b.1.symm
  refine ⟨sep, safe_disjoint _ sep, ?_⟩
  exact fun _ _ _ a b c => Prod.ext (a.1.symm.trans b.1) c

/-- For this language every identity model has a disjoint counterpart model
    with exactly the same truths at corresponding inhabited points. -/
theorem translation (p : Claim) (u : W) (x : A) :
    trueAt s Eq u x p ↔ trueAt (splitScene s) counterpart u (u,x) p := by
  induction p generalizing u x with
  | test _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih u x)
  | both _ _ ih jh => exact and_congr (ih u x) (jh u x)
  | may _ ih =>
    constructor
    · rintro ⟨v, y, hv, rep, h⟩
      exact ⟨v, (v,y), ⟨rfl,hv⟩, rep, (ih v y).mp h⟩
    · rintro ⟨v, ⟨w,y⟩, ⟨eq,hv⟩, rep, h⟩
      change v = w at eq
      subst w
      exact ⟨v, y, hv, rep, (ih v y).mpr h⟩

/-- Distinguishable intrinsic profiles demand at least as many bearers. -/
theorem different_profiles (plain : Intrinsic s) {K : Type} (world : K → W) (bearer : K → A)
    (live : ∀ k, s.atWorld (world k) (bearer k))
    (sep : ∀ j k, j ≠ k → ∃ i,
      ¬ (s.has (world j) (bearer j) i ↔ s.has (world k) (bearer k) i)) :
    ∀ j k, bearer j = bearer k → j = k := by
  obtain ⟨p, h⟩ := plain
  intro j k eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨i, diff⟩ := sep j k ne
  apply diff
  exact (h _ _ i (live j)).trans ((show p (bearer j) i ↔ p (bearer k) i by rw [eq]).trans
    (h _ _ i (live k)).symm)

/-- Lewis's example from section 4.2. False is here and true is the alternative. -/
def indexed : Scene Bool Unit where
  atWorld _ _ := True
  has w _ i := (if w then 6 else 5) = i

theorem humphrey :
    Accidental indexed Eq false () 5 ∧
    trueAt indexed Eq false () (.may (.test 6)) ∧ ¬ Intrinsic indexed ∧
    Accidental (splitScene indexed) counterpart false (false,()) 5 ∧
    trueAt (splitScene indexed) counterpart false (false,()) (.may (.test 6)) := by
  have var : Accidental indexed Eq false () 5 :=
    ⟨trivial, rfl, true, (), trivial, rfl, show 6 ≠ 5 by decide⟩
  have six : trueAt indexed Eq false () (.may (.test 6)) := ⟨true, (), trivial, rfl, rfl⟩
  exact ⟨var, six, fun h => (identity_iff _).mp h false () 5 var,
    ⟨⟨rfl,trivial⟩, (translation indexed _ false ()).mp var.2⟩,
    (translation indexed _ false ()).mp six⟩

/-- Some overlap is harmless even while accidental variation occurs elsewhere. -/
inductive Resident where
  | constantOne | localFive | localSix
open Resident

def hybrid : Scene Bool Resident where
  atWorld w x := x = constantOne ∨ (w = false ∧ x = localFive) ∨ (w = true ∧ x = localSix)
  has _ x i := (match x with | constantOne => 1 | localFive => 5 | localSix => 6) = i

def similar (x y : Resident) : Prop := (x = constantOne ↔ y = constantOne)

theorem limited_overlap :
    Intrinsic hybrid ∧ ¬ Disjoint hybrid ∧ Accidental hybrid similar false localFive 5 := by
  refine ⟨⟨hybrid.has false, fun _ _ _ _ => Iff.rfl⟩, ?_, ?_⟩
  · exact fun h => Bool.false_ne_true (h false true constantOne (Or.inl rfl) (Or.inl rfl))
  · exact ⟨Or.inr (Or.inl ⟨rfl,rfl⟩), rfl, true, localSix, Or.inr (Or.inr ⟨rfl,rfl⟩),
      by simp [similar], show 6 ≠ 5 by decide⟩

end Reconstruction

end Philosophy.Arguments.Counterparts
end
