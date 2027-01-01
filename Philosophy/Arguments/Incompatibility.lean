module

public import Philosophy.Arguments.Incompatibility.Readings
public import Philosophy.Arguments.Incompatibility.Comparison

/-!
# Brandom — Incompatibility and inference

Specify what the question permits us to vary before testing incompatibilities. Require a
possible selection to predict its result.
-/

@[expose] public section
namespace Philosophy.Arguments.Incompatibility

namespace Revision
open Comparison
open Reconstruction Comparison.Signal

abbrev Range := Nat → Nat → Prop
def asks {A Q : Type} (which : Q → Range) (r : Q) (B : Nat → Rule A)
    (n : Nat) (X : Ctx A) (p : A) := safe (which r) B n X p

def predicts (R : Range) (metal : Nat → Bool) (n : Nat) :=
  asks (fun r => r) R (fun j => conflict (metal j)) n (one press) (result true)

theorem all_draws (R : Range) (metal : Nat → Bool) (n : Nat) :
    predicts R metal n ↔ ∀ c, R n c → metal c = true :=
  ⟨fun h c e => ((Comparison.inclusion _ _).1.mp (h c e)).symm,
    fun h c e => (Comparison.inclusion _ _).1.mpr (h c e).symm⟩

-- 0,1 are already present, 2 and 3 are potential additions.
def copper (c : Nat) := decide (c ≠ 2)
def stock (added : Nat → Prop) : Range := fun _ c => c < 2 ∨ added c
def draw := stock (fun _ => False)
def extra (k : Nat) := stock (fun c => c = k)

theorem old : predicts current copper 0 ∧ ¬predicts robust copper 0 := by
  simp only [all_draws]
  constructor
  · rintro c e
    unfold current at e
    subst c
    rfl
  · intro h
    exact Bool.false_ne_true (h 2 ⟨by decide,by decide⟩)

theorem additions (p : Nat → Prop) :
    predicts (stock p) copper 0 ↔ ¬p 2 := by
  rw [all_draws]
  constructor
  · intro h hp
    exact Bool.false_ne_true (h 2 (.inr hp))
  · intro h c hc
    apply decide_eq_true
    rintro rfl
    exact h (hc.resolve_left (Nat.lt_irrefl _))

theorem probe : predicts draw copper 0 ∧ ¬predicts (extra 2) copper 0 ∧
    predicts (extra 3) copper 0 ∧ draw 0 1 ∧ ¬current 0 1 :=
  ⟨(additions _).mpr id,fun h => (additions _).mp h rfl,
    (additions _).mpr (by decide),.inl (by decide),Nat.zero_ne_one⟩

theorem old_scope {A Q : Type} (r : Q) (R : Range) (B : Nat → Rule A)
    (n : Nat) (X : Ctx A) (p : A) :
    asks (fun _ => R) r B n X p ↔ safe R B n X p := Iff.rfl

theorem returned {A Q : Type} (which : Q → Range) (r : Q)
    (B : Rule A) (n : Nat) (h : which r n n) (X : Ctx A) (p : A) :
    asks which r (fun _ => B) n X p ↔ Entails B X [p] :=
  Comparison.fixed h B X p

def permitted (available : Nat → Prop) (take : Nat → Prop) : Range :=
  fun _ c => (c < 2 ∨ available c) ∧ take c

theorem selective (available take : Nat → Prop) :
    predicts (permitted available take) copper 0 ↔ ¬(available 2 ∧ take 2) := by
  rw [all_draws]
  constructor
  · rintro h ⟨a,b⟩
    exact Bool.false_ne_true (h 2 ⟨.inr a,b⟩)
  · rintro h c ⟨hc,t⟩
    apply decide_eq_true
    rintro rfl
    exact h ⟨hc.resolve_left (Nat.lt_irrefl _),t⟩

theorem restrict_draw :
    predicts (permitted (· = 2) (· < 2)) copper 0 ∧
    permitted (· = 2) (· < 2) 0 1 :=
  ⟨(selective _ _).mpr (by decide),.inl (by decide),by decide⟩

def pick (R : Range) (m : Nat → Bool) (b : Bool) :=
  (∃ c, R 0 c) ∧ safe R (fun i => conflict (m i)) 0 (one press) (result b)

theorem empty : (∀ b, safe (fun _ _ => False) (fun i => conflict (copper i))
    0 (one press) (result b)) ∧ ∀ b, ¬pick (fun _ _ => False) copper b :=
  ⟨fun _ _ h => h.elim,fun _ h => h.1.elim (fun _ e => e)⟩

theorem nonempty {A : Type} {R : Range} {n : Nat} (someDraw : ∃ c, R n c)
    (B : Rule A) (X : Ctx A) (p : A) :
    safe R (fun _ => B) n X p ↔ Entails B X [p] := by
  obtain ⟨i,h⟩ := someDraw
  exact ⟨fun k => k i h,fun k _ _ => k⟩

theorem real_draw : pick draw copper true ∧ ¬pick (extra 2) copper true ∧
    (∃ k, extra 2 0 k) ∧ pick (fun _ c => c = 1) copper true ∧ (0:Nat) ≠ 1 := by
  refine ⟨⟨⟨1,probe.2.2.2.1⟩,probe.1⟩,fun h => probe.2.1 h.2,
    ⟨2,.inr rfl⟩,⟨⟨1,rfl⟩,?_⟩,Nat.zero_ne_one⟩
  rintro c rfl
  exact (Comparison.inclusion _ _).1.mpr rfl

end Revision

end Philosophy.Arguments.Incompatibility
end
