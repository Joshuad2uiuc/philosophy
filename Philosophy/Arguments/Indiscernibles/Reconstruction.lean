module

public import Std

/-!
# Leibniz and Black — Identity of indiscernibles

Can distance show that there are two spheres even if no description singles either one out?
-/

@[expose] public section
namespace Philosophy.Arguments.Indiscernibles

namespace Reconstruction

/-- A qualitative vocabulary with any number of unary and binary tests.
    No name, parameter constant or identity symbol occurs in the syntax. -/
structure Model (X : Type) where
  mono : Nat → X → Prop
  pair : Nat → X → X → Prop

inductive Formula where
  | test (p i : Nat)
  | rel (p i j : Nat)
  | neg (a : Formula)
  | conj (a b : Formula)
  | someVar (i : Nat) (a : Formula)

variable {X : Type}

def setAt (v : Nat → X) (i : Nat) (x : X) : Nat → X :=
  fun j => if j = i then x else v j

def holds (m : Model X) (v : Nat → X) : Formula → Prop
  | .test p i => m.mono p (v i)
  | .rel p i j => m.pair p (v i) (v j)
  | .neg a => ¬ holds m v a
  | .conj a b => holds m v a ∧ holds m v b
  | .someVar i a => ∃ x, holds m (setAt v i x) a

/-- Every free position refers to the chosen object. No outside parameters. -/
def UnarySame (m : Model X) (x y : X) : Prop :=
  ∀ a, holds m (fun _ => x) a ↔ holds m (fun _ => y) a

def Substitutable (m : Model X) (x y : X) : Prop :=
  ∀ a v i, holds m (setAt v i x) a ↔ holds m (setAt v i y) a

def ProfileSame (m : Model X) (x y : X) : Prop :=
  (∀ p, m.mono p x ↔ m.mono p y) ∧
  (∀ p z, m.pair p x z ↔ m.pair p y z) ∧
  (∀ p z, m.pair p z x ↔ m.pair p z y)

structure Match (m : Model X) (r : X → X → Prop) : Prop where
  forward : ∀ x, ∃ y, r x y
  backward : ∀ y, ∃ x, r x y
  mono : ∀ p x y, r x y → (m.mono p x ↔ m.mono p y)
  pair : ∀ p x y u v, r x y → r u v → (m.pair p x u ↔ m.pair p y v)

theorem transport (m : Model X) {r : X → X → Prop} (h : Match m r)
    (a : Formula) (v w : Nat → X) (same : ∀ i, r (v i) (w i)) :
    holds m v a ↔ holds m w a := by
  induction a generalizing v w with
  | test p i => exact h.mono p _ _ (same i)
  | rel p i j => exact h.pair p _ _ _ _ (same i) (same j)
  | neg a ih => exact not_congr (ih v w same)
  | conj a b ih jh => exact and_congr (ih v w same) (jh v w same)
  | someVar i a ih =>
    have step : ∀ x y, r x y →
        (holds m (setAt v i x) a ↔ holds m (setAt w i y) a) := by
      intro x y xy
      apply ih
      intro j
      unfold setAt
      split
      · exact xy
      · exact same j
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, xy⟩ := h.forward x
      exact ⟨y, (step x y xy).mp hx⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, xy⟩ := h.backward y
      exact ⟨x, (step x y xy).mpr hy⟩

theorem profiles (m : Model X) (x y : X) :
    Substitutable m x y ↔ ProfileSame m x y := by
  constructor
  · intro h
    refine ⟨fun p => ?_, fun p z => ?_, fun p z => ?_⟩
    · simpa only [holds, setAt, ite_true] using h (.test p 0) (fun _ => x) 0
    · simpa [holds, setAt] using h (.rel p 0 1) (fun _ => z) 0
    · simpa [holds, setAt] using h (.rel p 1 0) (fun _ => z) 0
  · rintro ⟨single, left, right⟩ a v i
    let r : X → X → Prop := fun b c => b = c ∨ (b = x ∧ c = y)
    have good : Match m r := by
      refine ⟨fun b => ⟨b, Or.inl rfl⟩, fun b => ⟨b, Or.inl rfl⟩, ?_, ?_⟩
      · rintro p b c (rfl | ⟨rfl, rfl⟩)
        · exact Iff.rfl
        · exact single p
      · rintro p b c u w (rfl | ⟨rfl, rfl⟩) (rfl | ⟨rfl, rfl⟩)
        · exact Iff.rfl
        · exact right p _
        · exact left p _
        · exact (left p _).trans (right p _)
    apply transport m good
    intro j
    unfold setAt
    split
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl

theorem unrestricted_predicates (x y : X) :
    (∀ p : X → Prop, p x ↔ p y) ↔ x = y := by
  constructor
  · exact fun h => (h (fun z => x = z)).mp rfl
  · rintro rfl _
    exact Iff.rfl

def Weak (m : Model X) (x y : X) : Prop :=
  ∃ p, (∀ z, ¬ m.pair p z z) ∧ (∀ u v, m.pair p u v → m.pair p v u) ∧ m.pair p x y

theorem weak_distinction (m : Model X) (x y : X) (d : Weak m x y) :
    x ≠ y ∧ ¬ Substitutable m x y := by
  obtain ⟨p, ir, _, xy⟩ := d
  exact ⟨fun eq => ir y (eq ▸ xy), fun sub =>
    ir y ((((profiles m x y).mp sub).2.1 p y).mp xy)⟩

/-- The four entries record centre-to-centre distances in miles. -/
def miles : Bool → Bool → Nat
  | false, false | true, true => 0
  | false, true | true, false => 2

def spheres : Model Bool where
  mono _ _ := True
  pair _ x y := miles x y = 2

theorem swap_match : Match spheres (fun x y => (!x) = y) := by
  refine ⟨fun x => ⟨!x, rfl⟩, fun y => ⟨!y, by cases y <;> rfl⟩,
    fun _ _ _ _ => Iff.rfl, ?_⟩
  rintro _ x _ u _ rfl rfl
  cases x <;> cases u <;> exact Iff.rfl

theorem black :
    UnarySame spheres false true ∧
    ¬ (∀ x y, UnarySame spheres x y → x = y) := by
  have h : UnarySame spheres false true :=
    fun a => transport _ swap_match a _ _ (fun _ => rfl)
  exact ⟨h, fun pii => Bool.false_ne_true (pii _ _ h)⟩

theorem separated (x y : Bool) (ne : x ≠ y) : Weak spheres x y := by
  refine ⟨0, ?_, ?_, ?_⟩
  · intro z
    cases z <;> exact (show 0 ≠ 2 by decide)
  · intro u v
    cases u <;> cases v <;> exact id
  · cases x <;> cases y <;> first | rfl | exact False.elim (ne rfl)

theorem relational_repair :
    (∀ x y, Substitutable spheres x y → x = y) ∧
    (UnarySame spheres false true ∧ Weak spheres false true) := by
  refine ⟨?_, black.1, separated false true Bool.false_ne_true⟩
  intro x y h
  exact Classical.byContradiction fun ne =>
    (weak_distinction _ _ _ (separated x y ne)).2 h

def erased : Model Bool where
  mono _ _ := True
  pair _ _ _ := False

theorem erase_distance :
    Substitutable erased false true ∧ ¬ Weak erased false true ∧ (false : Bool) ≠ true := by
  refine ⟨(profiles _ _ _).mpr ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    ?_, Bool.false_ne_true⟩
  rintro ⟨_, _, _, h⟩
  exact h

/-- Expose equality in binary slot zero. All former binary tests remain,
shifted one place. Still no name singles out an object. -/
def withEquality (m : Model X) : Model X where
  mono := m.mono
  pair
    | 0 => Eq
    | n+1 => m.pair n

theorem substitution_with_equality (m : Model X) (x y : X) :
    Substitutable (withEquality m) x y ↔ x = y := by
  constructor
  · intro h
    have probe := ((profiles _ _ _).mp h).2.1 0 y
    exact probe.mpr rfl
  · rintro rfl _ _ _
    exact Iff.rfl

theorem preserve_equality (m : Model X) (r : X → X → Prop) (h : Match m r)
    (identities : ∀ x y u v, r x y → r u v → (x = u ↔ y = v)) :
    Match (withEquality m) r := by
  refine ⟨h.forward,h.backward,h.mono,?_⟩
  intro p x y u v xy uv
  cases p with
  | zero => exact identities _ _ _ _ xy uv
  | succ n => exact h.pair n _ _ _ _ xy uv

/-- One unary test available with a name and equality is "x = that
named object". Naming acts as a fixed point while x varies. -/
def marked (m : Model X) (a : X) : Model X where
  mono
    | 0 => fun x => x = a
    | n+1 => m.mono n
  pair := (withEquality m).pair

theorem naming_matters :
    UnarySame (withEquality spheres) false true ∧
    ¬ Substitutable (withEquality spheres) false true ∧
    ¬ UnarySame (marked spheres false) false true := by
  have lift := preserve_equality spheres _ swap_match (by
    rintro x _ u _ rfl rfl
    cases x <;> cases u <;> simp)
  exact ⟨fun p => transport _ lift p _ _ (fun _ => rfl),
    fun h => Bool.false_ne_true ((substitution_with_equality _ _ _).mp h),
    fun h => Bool.false_ne_true ((h (.test 0 0)).mp rfl).symm⟩

end Reconstruction

end Philosophy.Arguments.Indiscernibles
end
