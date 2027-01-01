module

public import Init

/-!
# Recovering information from observations

What the chariot calls a basis, the consequence argument calls a view.
The predicate proof below is constructive. It accepts an observation when some case
producing it satisfies the claim. It rejects unobserved inputs. The
criterion leaves the subject matter and admissible cases to the reader.

For arbitrary values `Recovers` requires a total decoder. The extension
theorems in `Philosophy.Logic.Observation.Value` use Mathlib.
-/

@[expose] public section
namespace Philosophy.Logic.Observation

universe u v w
variable {X : Type u} {A : Type v}

/-- A single predicate on observations answers the question in every case. -/
def Descends (view : X → A) (p : X → Prop) : Prop :=
  ∃ q : A → Prop, ∀ x, p x ↔ q (view x)

/-- Cases indistinguishable to the observer must agree on the claim. -/
theorem descends_iff (view : X → A) (p : X → Prop) :
    Descends view p ↔ ∀ x y, view x = view y → (p x ↔ p y) := by
  constructor
  · rintro ⟨q, h⟩ x y e
    exact (h x).trans ((congrArg q e).to_iff.trans (h y).symm)
  · intro h
    refine ⟨fun a => ∃ x, view x = a ∧ p x, ?_⟩
    exact fun y => ⟨fun hy => ⟨y, rfl, hy⟩, fun ⟨x, hx, hp⟩ => (h x y hx).mp hp⟩

/-- A one-way preservation test suffices because equality is symmetric. -/
theorem descends_iff_preserved (view : X → A) (p : X → Prop) :
    Descends view p ↔ ∀ x y, view x = view y → p x → p y :=
  (descends_iff view p).trans
    ⟨fun h x y e => (h x y e).mp, fun h x y e => ⟨h x y e, h y x e.symm⟩⟩

/-- Restrict the inputs before testing agreement. The observer need not
know whether an arbitrary case is admissible. -/
theorem descends_on_iff (view : X → A) (allowed p : X → Prop) :
    Descends (fun x : Subtype allowed => view x.val) (fun x => p x.val) ↔
      ∀ x y, allowed x → allowed y → view x = view y → (p x ↔ p y) :=
  (descends_iff _ _).trans
    ⟨fun h x y hx hy => h ⟨x, hx⟩ ⟨y, hy⟩, fun h x y => h _ _ x.property y.property⟩

variable {B : Type w}

/-- A rule on *all* observations gives the right value on each realized input. -/
def Recovers (view : X → A) (value : X → B) : Prop :=
  ∃ decode : A → B, ∀ x, decode (view x) = value x

end Philosophy.Logic.Observation
end
