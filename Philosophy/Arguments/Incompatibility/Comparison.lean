module

public import Philosophy.Arguments.Incompatibility.Reconstruction

/-!
# Brandom — Incompatibility and inference

Does the incompatibility test license what follows on the stated information, including a
material reason that further information can defeat?
-/

@[expose] public section
namespace Philosophy.Arguments.Incompatibility

namespace Comparison

open Reconstruction
def safe {A : Type} (R : Nat → Nat → Prop) (B : Nat → Rule A)
    (n : Nat) (X : Ctx A) (p : A) :=
  ∀ m, R n m → Entails (B m) X [p]

def robust (n m : Nat) := n ≤ m ∧ m ≤ 3
def current (n m : Nat) := n = m

theorem strengthening {A : Type} {B : Rule A} (up : Persists B)
    {X Y : Ctx A} {p : A} (incl : sub X Y) (h : Entails B X [p]) :
    Entails B Y [p] := by
  intro Z hz
  exact up (fun a ha => ha.imp id (incl a)) (h Z hz)

theorem fixed {A : Type} {R : Nat → Nat → Prop} {n : Nat} (self : R n n)
    (B : Rule A) (X : Ctx A) (p : A) :
    safe R (fun _ => B) n X p ↔ Entails B X [p] :=
  ⟨fun h => h n self, fun h _ _ => h⟩

inductive Hue where | crimson | redHue | green
open Hue
def color : Rule Hue := fun X => X green ∧ (X crimson ∨ X redHue)
theorem stable {R : Nat → Nat → Prop} {n : Nat} (self : R n n) :
    safe R (fun _ => clashes) n (pair Claim.berry Claim.red) Claim.unripe ∧
    ¬safe R (fun _ => clashes) n nilC Claim.berry ∧
    safe R (fun _ => color) n (one crimson) redHue ∧
    ¬color (one crimson) := by
  rw [fixed self, fixed self, fixed self]
  refine ⟨fruit_inference.2.1, false_positive.2, (singleton _ _ _).mpr ?_, by simp [color, one]⟩
  intro Z h
  simp [color, plus, one] at h ⊢
  exact h

inductive Signal where | press | result (starts : Bool)
open Signal
def conflict (b : Bool) : Rule Signal := fun X =>
  X (result (!b)) ∧ (X press ∨ X (result b))

theorem inclusion (b q : Bool) :
    (Entails (conflict b) (one press) [result q] ↔ q = b) ∧
    ¬conflict b (one press) ∧ ¬conflict b (one (result b)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have k := (singleton _ _ _).mp h (one (result b))
    cases b <;> cases q <;> simp [conflict, plus, one] at k ⊢ <;> assumption
  · rintro rfl
    refine (singleton _ _ _).mpr ?_
    intro Z h
    cases q <;> simp [conflict, plus, one] at h ⊢ <;> exact h
  · simp [conflict, one]
  · cases b <;> simp [conflict, one]

def run (n : Nat) := decide ((n < 1 ∨ 2 ≤ n) ∧ n < 3)
def grants (R : Nat → Nat → Prop) (n : Nat) (b : Bool) :=
  safe R (fun i => conflict (run i)) n (one press) (result b)
theorem test (R : Nat → Nat → Prop) (n : Nat) (b : Bool) :
    grants R n b ↔ ∀ m, R n m → b = run m :=
  ⟨fun h m j => (inclusion _ _).1.mp (h m j),
   fun h m j => (inclusion _ _).1.mpr (h m j)⟩

theorem future :
    ¬grants robust 0 true ∧ ¬grants robust 1 true ∧ ¬grants robust 1 false ∧
    ¬grants robust 2 true ∧ ¬grants robust 3 true ∧ grants robust 3 false := by
  simp only [test]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · have bad := h 1 ⟨by decide, by decide⟩
    simp [run] at bad
  · have bad := h 1 ⟨by decide, by decide⟩
    simp [run] at bad
  · have bad := h 2 ⟨by decide, by decide⟩
    simp [run] at bad
  · have bad := h 3 ⟨by decide, by decide⟩
    simp [run] at bad
  · have bad := h 3 ⟨by decide, by decide⟩
    simp [run] at bad
  · rintro m ⟨a,b⟩
    rw [Nat.le_antisymm b a]
    rfl

theorem now :
    grants current 0 true ∧ ¬grants current 1 true ∧ grants current 1 false ∧
    grants current 2 true ∧ ¬grants current 3 true ∧ grants current 3 false := by
  simp [test, current, run]

def sameInputs (n m : Nat) :=
  n ≤ m ∧ (n < 1 ↔ m < 1) ∧ (2 ≤ n ↔ 2 ≤ m) ∧ (n < 3 ↔ m < 3)

theorem inputs (n : Nat) (b : Bool) :
    grants sameInputs n b ↔ grants current n b := by
  rw [test, test]
  refine ⟨fun h m e => h m (by unfold current at e; subst m; exact ⟨Nat.le_refl n, Iff.rfl, Iff.rfl, Iff.rfl⟩), ?_⟩
  rintro h m ⟨_, u,v,w⟩
  rw [h n rfl]
  simp [run, u, v, w]

theorem restricted :
    grants sameInputs 0 true ∧ ¬grants sameInputs 1 true ∧ grants sameInputs 1 false ∧
    grants sameInputs 2 true ∧ ¬grants sameInputs 3 true ∧ grants sameInputs 3 false ∧
    robust 0 0 ∧ current 0 0 ∧ sameInputs 0 0 := by
  simp only [inputs]
  exact ⟨now.1, now.2.1, now.2.2.1, now.2.2.2.1, now.2.2.2.2.1,
    now.2.2.2.2.2, ⟨Nat.le_refl _, by decide⟩, rfl, ⟨Nat.le_refl _, Iff.rfl, Iff.rfl, Iff.rfl⟩⟩

def keeps {A K : Type} (R : A → A → Prop) (key : A → K)
    (f : A → Bool) (x : A) (q : Bool) :=
  ∀ y, R x y → key x = key y → Entails (conflict (f y)) (one press) [result q]

theorem adequate {A K : Type} (R : A → A → Prop) (key : A → K) (f : A → Bool) :
    (∀ x, keeps R key f x (f x)) ↔
      ∀ x y, R x y → key x = key y → f x = f y :=
  ⟨fun h x y a b => (inclusion _ _).1.mp (h x y a b),
   fun h x y a b => (inclusion _ _).1.mpr (h x y a b)⟩

structure Log where
  assigned : Bool
  power : Bool
  other : Nat
def entry (n : Nat) : Log := ⟨decide (n < 1 ∨ 2 ≤ n), decide (n < 3), 0⟩
def effect (fixKey fixPower : Bool) (x : Log) :=
  (x.assigned || fixKey) && (x.power || fixPower)

theorem repair :
    (∀ n, effect false false (entry n) = run n) ∧
    run 1 = run 3 ∧ effect true false (entry 1) = true ∧
    effect true false (entry 3) = false ∧
    ¬keeps robust run (fun n => effect true false (entry n)) 1 true := by
  refine ⟨fun n => by simp [effect, entry, run], rfl, rfl, rfl, fun h => ?_⟩
  have bad := (inclusion _ _).1.mp (h 3 ⟨by decide, by decide⟩ rfl)
  contradiction

theorem minimal {K : Type} (key : Log → K) :
    (∀ a b x, keeps (fun _ _ => True) key (effect a b) x (effect a b x)) ↔
    ∀ x y, key x = key y → x.assigned = y.assigned ∧ x.power = y.power := by
  simp only [adequate]
  constructor
  · intro h x y e
    exact ⟨by simpa [effect] using h false true x y trivial e,
           by simpa [effect] using h true false x y trivial e⟩
  · intro h a b x y _ e
    simp [effect, (h x y e).1, (h x y e).2]

theorem noise (a b : Bool) (x : Log) :
    keeps (fun _ _ => True) (fun y => (y.assigned, y.power)) (effect a b) x (effect a b x) :=
  (minimal (fun y => (y.assigned, y.power))).mpr
    (fun _ _ h => Prod.mk.inj h) a b x

end Comparison

end Philosophy.Arguments.Incompatibility
end
