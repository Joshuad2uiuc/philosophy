module

public import Std

/-!
# Does mutual presupposition rule out recovery?

Sergij Bulgakov, *The Tragedy of Philosophy*, I.1–2, Russian text in
*Сочинения* I (Nauka, 1993), pp. 325–326, 329. The three moments are the
personal subject, its determinate nature and the actuality of their union.
Bulgakov reads these through the subject, predicate and copula of judgment.

Here we test a limited consequence of that reading. A proposed source
determines a target when one rule gives the target in every admitted case.
This requirement concerns information. It leaves open explanation,
dialectical development and the ontological status of all three moments.
The finite examples below are our constructions. We use Lean functions
and ordinary equality throughout, with classical choice only for the
general existence of a decoder given separation.
-/

@[expose] public section
namespace Philosophy.Critiques.Bulgakov

variable {W A B : Type}

/-- The same decoder must work across all cases in W. -/
def Recovers (view : W → A) (target : W → B) : Prop :=
  ∃ decode : A → B, ∀ w, decode (view w) = target w

theorem Recovers.agree {view : W → A} {target : W → B}
    (h : Recovers view target) {x y : W} (eq : view x = view y) :
    target x = target y := by
  obtain ⟨f, hf⟩ := h
  exact (hf x).symm.trans ((congrArg f eq).trans (hf y))

theorem no_recovery {view : W → A} {target : W → B} (x y : W)
    (eq : view x = view y) (neq : target x ≠ target y) :
    ¬ Recovers view target :=
  fun h => neq (h.agree eq)

/-- A fallback supplies the decoder on inputs that never occur. -/
theorem recovery_iff (view : W → A) (target : W → B) (fallback : B) :
    Recovers view target ↔ ∀ x y, view x = view y → target x = target y := by
  classical
  constructor
  · exact fun h _ _ => h.agree
  · intro same
    refine ⟨fun a => if h : ∃ w, view w = a then target h.choose else fallback, ?_⟩
    intro w
    have h : ∃ v, view v = view w := ⟨w, rfl⟩
    simp only [dite_eq_left h]
    exact same _ _ h.choose_spec

namespace Judgment

inductive Role where
  | subject | predicate | copula
  deriving DecidableEq

/-- A separate slot per role. Absence records that the slot has no
occupant. These bits test dependence among values, without assigning a
two-valued metaphysics to Bulgakov. -/
abbrev Display (W : Type) := Role → W → Option Bool

def Mutual (d : Display W) : Prop :=
  ∀ r s w, (d r w).isSome = (d s w).isSome

/-- The contents can differ even though all are recoverable. -/
def orient : Role → Option Bool → Option Bool
  | .predicate => Option.map Bool.not
  | _ => id

def linked : Display (Option Bool) := orient

theorem mutual_with_recovery :
    Mutual linked ∧
    linked .subject (some true) ≠ linked .predicate (some true) ∧
    ∀ r s, Recovers (linked r) (linked s) := by
  refine ⟨?_, by decide, ?_⟩
  · intro r s w
    cases r <;> cases s <;> cases w <;> rfl
  · intro r s
    refine ⟨fun x => orient s (orient r x), ?_⟩
    rintro (_ | b)
    · cases r <;> rfl
    · cases r <;> cases b <;> rfl

/-- In the second family all three slots still open or close together.
When open their occupants can vary independently. -/
def free : Display (Option (Role → Bool)) := fun r w => w.map (fun f => f r)

theorem mutual_without_recovery :
    Mutual free ∧ ∀ r s, r ≠ s → ¬ Recovers (free r) (free s) := by
  constructor
  · intro r s w
    cases w <;> rfl
  · intro r s h
    apply no_recovery (some fun _ => false) (some fun i => decide (i = s))
    · simp [free, h]
    · simp [free]

end Judgment
end Philosophy.Critiques.Bulgakov
