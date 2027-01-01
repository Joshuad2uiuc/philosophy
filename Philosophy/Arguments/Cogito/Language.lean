module

public import Std

@[expose] public section
namespace Philosophy.Arguments.Cogito

namespace Inquiry
abbrev Claim (W : Type) := W → Prop
abbrev Relation (W : Type) := W → W → Prop
variable {W : Type}
def together (p q : Claim W) : Claim W := fun w => p w ∧ q w
def denies (p : Claim W) : Claim W := fun w => ¬ p w
def necessarily (r : Relation W) (p : Claim W) : Claim W :=
  fun w => ∀ v, r w v → p v
def possibly (r : Relation W) (p : Claim W) : Claim W :=
  fun w => ∃ v, r w v ∧ p v
def Supports (p q : Claim W) := (∃ w, p w) ∧ ∀ w, p w → q w
def Counterexample (p q : Claim W) := ∃ w, p w ∧ ¬ q w
def Attacks (p q : Claim W) := Supports p (denies q) ∧ ∃ w, q w
scoped infixr:62 " alongside " => together
scoped infix:40 " supports " => Supports
scoped infix:40 " challenges " => Counterexample
scoped infix:40 " attacks " => Attacks
scoped notation:75 "everywhere[" r "] " p:76 => necessarily r p
scoped notation:75 "somewhere[" r "] " p:76 => possibly r p

theorem chain {p q s : Claim W} (a : p supports q) (b : q supports s) :
    p supports s := ⟨a.1, fun w pw => b.2 w (a.2 w pw)⟩
theorem refute {p q : Claim W} (objection : p challenges q) : ¬ (p supports q) := by
  obtain ⟨w,pw,nq⟩ := objection
  exact fun proof => nq (proof.2 w pw)
theorem modal_transfer {p q : Claim W} (r : Relation W) (step : p supports q)
    (w : W) (all : (everywhere[r] p) w) : (everywhere[r] q) w :=
  fun v reach => step.2 v (all v reach)
/-- Interpret claims via a projection from richer cases to simpler cases. -/
def readAs {V : Type} (forget : V → W) (p : Claim W) : Claim V :=
  fun v => p (forget v)

/-- Cover every old case to avoid losing counterexamples or witnesses. -/
theorem translate {V : Type} (f : V → W) (covers : ∀ w, ∃ v, f v = w) (p q : Claim W) :
    (readAs f p supports readAs f q) ↔ (p supports q) := by
  constructor
  · rintro ⟨⟨v,h⟩,step⟩
    refine ⟨⟨f v,h⟩,?_⟩
    intro w
    obtain ⟨v,rfl⟩ := covers w
    exact step v
  · rintro ⟨⟨w,h⟩,step⟩
    obtain ⟨v,rfl⟩ := covers w
    exact ⟨⟨v,h⟩,fun u => step (f u)⟩

theorem translate_challenge {V : Type} (f : V → W) (covers : ∀ w, ∃ v, f v = w)
    (p q : Claim W) : (readAs f p challenges readAs f q) ↔ (p challenges q) := by
  constructor
  · rintro ⟨v,h,bad⟩
    exact ⟨f v,h,bad⟩
  · rintro ⟨w,h,bad⟩
    obtain ⟨v,rfl⟩ := covers w
    exact ⟨v,h,bad⟩
end Inquiry

end Philosophy.Arguments.Cogito
