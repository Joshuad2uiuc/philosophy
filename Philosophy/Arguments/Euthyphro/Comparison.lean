module

public import Philosophy.Arguments.Euthyphro.Reconstruction

/-!
# Plato — The Euthyphro dilemma

Do the stated agreements supply the unanimous love needed to classify the son's prosecution as
pious?
-/

@[expose] public section
namespace Philosophy.Arguments.Euthyphro

namespace Comparison
open Reconstruction
structure Facts where
  love : Bool := false
  just : Bool := false
  law : Bool := false
  guilty : Bool := false
  hate : Bool := false
  family : Bool := false

def byRule (r : Facts) := r.guilty && r.family
def clear (r : Facts) := r.love || r.just || byRule r
def shortcut (r : Facts) := clear r || (r.guilty && r.law)
def authority (r : Facts) := clear r || r.guilty
abbrev Account := Facts → Facts → Bool
def shared : Account := fun p q =>
  (p.love && q.love) || (p.just && q.just) || (byRule p && byRule q)
def each (f : Facts → Bool) : Account := fun p q => f p && f q
def tests (r : Account) :=
  let both := fun x => r x x
  [both {love:=true}, both {just:=true}, both {law:=true},
   both {law:=true,guilty:=true}, both {hate:=true},
   both {law:=true,guilty:=true,family:=true},
   r {law:=true,guilty:=true,just:=true} {law:=true},
   r {guilty:=true,love:=true} {guilty:=true,family:=true}]
theorem punishment : tests (each shortcut) =
    [true,true,false,true,false,true,false,true] := by decide
theorem one_reason : tests shared =
    [true,true,false,false,false,true,false,false] := by decide
theorem individual : tests (each clear) =
    [true,true,false,false,false,true,false,true] := by decide
theorem expert : tests (each authority) =
    [true,true,false,true,false,true,false,true] := by decide

def guilt : Facts := {law:=true,guilty:=true}
def ruleOnly : Facts := {law:=true,family:=true}
def combined : Facts := {law:=true,guilty:=true,family:=true}
theorem attribution :
    clear guilt = false ∧ clear ruleOnly = false ∧ clear combined = true ∧
    clear {law:=true} = false ∧
    each clear guilt ruleOnly = false ∧ each clear combined {law:=true} = false ∧
    each clear guilt {ruleOnly with love:=true} = false ∧
    each clear combined {law:=true,love:=true} = true := by decide
theorem extra :
    let x : Facts := {guilty:=true}
    each shortcut x x = false ∧ each authority x x = true := by decide

variable {G : Type}
-- A completion records the further approvals and judgments of justice left open.
def accepts (facts : G → Facts) (just loves : G → Prop) :=
  ∀ g, ((facts g).just = true → just g) ∧
    ((facts g).guilty = true → (facts g).family = true → just g) ∧
    ((facts g).love = true → loves g) ∧ (just g → loves g)
def least (r : Facts) := r.just || byRule r
theorem compatible (f : G → Facts) :
    accepts f (fun g => least (f g) = true) (fun g => clear (f g) = true) ∧
    accepts f (fun _ => True) (fun _ => True) := by
  constructor
  · intro g; simp [least,byRule,clear]; grind
  · intro g; simp

theorem entitlement (f : G → Facts) :
    (∀ just loves, accepts f just loves → ∀ g, loves g) ↔ ∀ g, clear (f g) = true := by
  constructor
  · exact fun h => h _ _ (compatible f).1
  · intro h _ _ p g
    obtain ⟨j,r,l,a⟩ := p g
    have k := h g
    simp only [clear,byRule,Bool.or_eq_true,Bool.and_eq_true] at k
    rcases k with (u|u)|⟨u,v⟩
    · exact l u
    · exact a (j u)
    · exact a (r u v)

def verdict (f : G → Facts) : Scene Unit G Nat :=
  ⟨fun _ _ => ∀ g, clear (f g) = true,fun g _ => clear (f g) = true,0,1,2⟩

theorem return_test (f : G → Facts) (h : ∀ g, clear (f g) = true) :
    (verdict f).holds () (verdict f).piety ∧
    (∃ e, (verdict f).Unified e) ∧
    ¬(∃ e, ({verdict f with approved:=0} : Scene Unit G Nat).Unified e) := by
  refine ⟨h,?_,?_⟩
  · exact ((verdict f).explanation_criterion (fun _ => ⟨Iff.rfl,Iff.rfl⟩)
      (fun _ => Iff.rfl) ⟨(),h⟩).mpr ⟨by simp [verdict],by simp [verdict],by simp [verdict]⟩
  · intro e
    let s := ({verdict f with approved:=0} : Scene Unit G Nat)
    exact ((s.explanation_criterion (fun _ => ⟨Iff.rfl,Iff.rfl⟩)
      (fun _ => Iff.rfl) ⟨(),h⟩).mp e).2.2 rfl
end Comparison

end Philosophy.Arguments.Euthyphro
end
