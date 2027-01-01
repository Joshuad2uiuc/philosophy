module

public import Mathlib.Logic.Relation

/-!
# Translating local path constructors to Mathlib

Use `directed` or `from_head` for zero or more directed steps, `nonempty`
for one or more, and `reversible` for equivalence closure. Pass the local induction
principle, for example `directed Path.rec`. Lean infers the constructors
from its type. An additional way to build a path requires a new argument.

Keep bounds, seeds, modes and the interpretation of an edge in the study
where they are defined. The translations here leave all relations arbitrary.
-/

@[expose] public section
namespace Philosophy.Logic.Paths
open Relation

variable {X : Type*} {r : X → X → Prop} {x y : X}

/-- A path starts at a fixed point and can grow by one edge on the right. -/
theorem directed {p : X → Prop}
    {zero : p x} {step : ∀ {a b}, p a → r a b → p b}
    (elim : ∀ {motive : ∀ z, p z → Prop}, motive x zero →
      (∀ {a b} (q : p a) (e : r a b), motive a q → motive b (step q e)) →
      ∀ {z} (h : p z), motive z h) :
    p y ↔ ReflTransGen r x y := by
  constructor
  · exact elim (motive := fun z _ => ReflTransGen r x z) .refl (fun _ e ih => .tail ih e)
  · intro h
    induction h with
    | refl => exact zero
    | tail _ e ih => exact step ih e

/-- Equivalent presentation with the first edge exposed. -/
theorem from_head {p : X → X → Prop}
    {stay : ∀ a, p a a} {step : ∀ {a b c}, r a b → p b c → p a c}
    (elim : ∀ {motive : ∀ a b, p a b → Prop}, (∀ a, motive a a (stay a)) →
      (∀ {a b c} (e : r a b) (h : p b c), motive b c h → motive a c (step e h)) →
      ∀ {a b} (h : p a b), motive a b h) :
    p x y ↔ ReflTransGen r x y := by
  constructor
  · exact elim (motive := fun a b _ => ReflTransGen r a b) (fun _ => .refl)
      (fun e _ ih => .head e ih)
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact stay _
    | head e _ ih => exact step e ih

/-- At least one step is required. -/
theorem nonempty {p : X → Prop}
    {one : ∀ {b}, r x b → p b} {step : ∀ {a b}, p a → r a b → p b}
    (elim : ∀ {motive : ∀ z, p z → Prop}, (∀ {b} (e : r x b), motive b (one e)) →
      (∀ {a b} (q : p a) (e : r a b), motive a q → motive b (step q e)) →
      ∀ {z} (h : p z), motive z h) :
    p y ↔ TransGen r x y := by
  constructor
  · exact elim (motive := fun z _ => TransGen r x z) (fun e => .single e)
      (fun _ e ih => .tail ih e)
  · intro h
    induction h with
    | single e => exact one e
    | tail _ e ih => exact step ih e

/-- Steps can be reversed, composed or omitted. -/
theorem reversible {p : X → X → Prop}
    {stay : ∀ a, p a a} {edge : ∀ {a b}, r a b → p a b}
    {back : ∀ {a b}, p a b → p b a} {join : ∀ {a b c}, p a b → p b c → p a c}
    (elim : ∀ {motive : ∀ a b, p a b → Prop}, (∀ a, motive a a (stay a)) →
      (∀ {a b} (e : r a b), motive a b (edge e)) →
      (∀ {a b} (h : p a b), motive a b h → motive b a (back h)) →
      (∀ {a b c} (h : p a b) (k : p b c), motive a b h → motive b c k → motive a c (join h k)) →
      ∀ {a b} (h : p a b), motive a b h) :
    p x y ↔ EqvGen r x y := by
  constructor
  · exact elim (motive := fun a b _ => EqvGen r a b) (.refl ·) (fun e => .rel _ _ e)
      (fun _ ih => .symm _ _ ih) (fun _ _ i j => .trans _ _ _ i j)
  · intro h
    induction h with
    | refl a => exact stay a
    | rel _ _ e => exact edge e
    | symm _ _ _ ih => exact back ih
    | trans _ _ _ _ _ i j => exact join i j

/-- A claim preserved at each edge holds throughout a directed path. -/
theorem forward {p : X → Prop} (path : ReflTransGen r x y)
    (step : ∀ a b, r a b → p a → p b) (start : p x) : p y := by
  induction path with
  | refl => exact start
  | tail _ edge ih => exact step _ _ edge ih

/-- Carry a requirement back to its starting point. The edges remain directed. -/
theorem backward {p : X → Prop} (path : ReflTransGen r x y)
    (step : ∀ a b, r a b → p b → p a) : p y → p x := by
  induction path with
  | refl => exact id
  | tail _ edge ih => exact fun h => ih (step _ _ edge h)

/-- Apply Mathlib's minimality result with an explicit equivalence premise. -/
theorem respects {s : X → X → Prop} (eq : Equivalence s)
    (step : ∀ a b, r a b → s a b) (path : EqvGen r x y) : s x y := by
  let _ := eq.isEquiv
  exact eqvGen_le step x y path

end Philosophy.Logic.Paths
end
